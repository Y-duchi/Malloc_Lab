/*
 * mm-naive.c
 * - 가장 빠르지만, 메모리 효율은 가장 떨어지는 malloc 패키지
 *
 * 이 단순한 방식에서는 블록을 할당할 때 brk 포인터를 그냥 증가시키기만 한다.
 * 각 블록은 순수 payload(사용자가 실제로 쓰는 데이터 공간)만 가진다.
 * header나 footer는 따로 두지 않는다.
 * 블록들은 절대 coalescing(인접한 빈 블록 병합)되지 않고, 재사용도 되지 않는다.
 * realloc은 mm_malloc과 mm_free를 직접 호출하는 방식으로 구현되어 있다.
 *
 * 학생들에게:
 * 이 헤더 주석은 지우고,
 * 자신이 구현한 방식의 전체적인 아이디어를 설명하는 주석으로 바꾸시오.
 */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

/*********************************************************
 * 학생들에게:
 * 다른 작업을 하기 전에,
 * 아래 struct에 팀 정보를 먼저 작성하시오.
 ********************************************************/
team_t team = {
    /* 팀 이름 */
    "ateam",
    /* 첫 번째 팀원의 이름 전체 */
    "YeoSeoJin",
    /* 첫 번째 팀원의 이메일 주소 */
    "du822623@gmail.com",
    /* 두 번째 팀원의 이름 전체 (없으면 빈 문자열) */
    "",
    /* 두 번째 팀원의 이메일 주소 (없으면 빈 문자열) */
    ""};

/* word(4바이트) 또는 double word(8바이트) 정렬 */
#define ALIGNMENT 8

/* size를 ALIGNMENT의 배수 중 가장 가까운 값으로 올림 */
#define ALIGN(size) (((size) + (ALIGNMENT - 1)) & ~0x7)

#define SIZE_T_SIZE (ALIGN(sizeof(size_t)))

#define WSIZE 4             // 워드
#define DSIZE 8             // 더블워드
#define CHUNKSIZE (1 << 7) // 4096byte

#define MAX(x, y) ((x) > (y) ? (x) : (y))                               // MAX 값 반환
#define PACK(size, alloc) ((size) | (alloc))                            // 헤더/푸터 안에 (블록크기 | 할당 여부)
#define GET(p) (*(unsigned int *)(p))                                   // 주소 p에 들어있는 헤더/푸터 값을 읽기
#define PUT(p, val) (*(unsigned int *)(p) = (val))                      // 주소 p에 val을 써라
#define GET_SIZE(p) (GET(p) & ~0x7)                                     // 헤더/푸터 값에서 크기 부분만 꺼내라
#define GET_ALLOC(p) (GET(p) & 0x1)                                     // 헤터/푸터 값에서 할당 여부만 꺼내라
#define HDRP(bp) ((char *)(bp) - WSIZE)                                 // 헤더 주소 구하기
#define FTRP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)            // 푸터 주소 구하기
#define NEXT_BLKP(bp) ((char *)(bp) + GET_SIZE(((char *)(bp) - WSIZE))) // 다음 블록의 시작 페이로드 찾기
#define PREV_BLKP(bp) ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE))) // 이전 블록의 시작 페이로드 찾기
#define PTRSIZE sizeof(void *)
#define PRED(bp) (*(char **)(bp))   // free 블록의 이전 free블록 포인터
#define SUCC(bp) (*(char **)((char *)(bp) + PTRSIZE))   // free 블록의 다음 free 블록 포인터
#define MINFBLOCK (2 * PTRSIZE + DSIZE)     // pred 8, succ 8, header 4, footer 4 = 최소 24바이트 필요

static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *first_fit(size_t asize);
static void place(void *bp, size_t asize);
static void insert_free(void *bp);
static void remove_free(void *bp);

static char *heap_listp;    // 힙 리스트
static char *free_listp;    // explicit 가용 리스트

/*
 * mm_init
 * - malloc 패키지를 초기화하는 함수
 */
int mm_init(void)
{
    // 4*4 사이즈 공간
    if ((heap_listp = mem_sbrk(4 * WSIZE)) == (void *)-1)
        return -1;
    PUT(heap_listp, 0);                            // 첫 4byte에 0을 넣음, 정렬을 맞추는 용도, alignment padding
    PUT(heap_listp + (1 * WSIZE), PACK(DSIZE, 1)); // heap_listp + 4 위치에 크기8 | 할당1을 넣음 -> 헤더값은 9, prologue header
    PUT(heap_listp + (2 * WSIZE), PACK(DSIZE, 1)); // heap_listp + 8 위치에 크기8 | 할당1을 넣음 -> 푸터값은 9, prologue footer
    PUT(heap_listp + (3 * WSIZE), PACK(0, 1));     // 힙의 끝을 나타냄, epilogue header
    heap_listp += (2 * WSIZE);                     // 8byte를 옮겨서 payload의 시작주소로 옮김 -> 다른 블록을 찾기 쉬워지기 때문

    free_listp = NULL;                          // 시작 시 비어 있음

    if (extend_heap(CHUNKSIZE / WSIZE) == NULL) // 실제로 쓸 수 있는 큰 free block 붙이기
        return -1;
    return 0;
}

/*
 * extend_heap
 * - 힙 확장 + 새 빈 블록 생성 + epilogue 갱신 + coalesce
 */
// static : 이 함수 안에서만 사용하겠다
// void * : 새로 만든 가용 블록의 payload 시작주소(bp)를 반환
static void *extend_heap(size_t words)
{
    // 새로 만든 블록의 payload 시작 주소
    char *bp;
    // 실제로 힙을 얼마나 늘릴지, byte 단위
    size_t size;

    // 정렬 맞추기. 홀수면 1 더해서 짝수로 맞춤, 짝수라면 그대로 씀
    size = (words % 2) ? (words + 1) * WSIZE : words * WSIZE;

    // 힙을 size만큼 늘리고, 새로 확보한 영영의 시작 주소를 bp에 저장, 실패하면 NULL 반환

    if ((long)(bp = mem_sbrk(size)) == -1)
        return NULL;
    PUT(HDRP(bp), PACK(size, 0));         // 예전 epilogue 자리에 새 free block header 기록
    PUT(FTRP(bp), PACK(size, 0));         // 새 free block의 맨 끝에 footer 기록
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1)); // 다음 블록의 header 위치에 새 epilogue를 기록

    // 앞 블록이 free면 방금 만든 free block과 바로 합친 뒤 그 주소를 반환
    return coalesce(bp);
}

/*
 * mm_malloc
 * - 요청한 크기의 블록을 할당하고, 필요하면 힙을 확장한다
 */
void *mm_malloc(size_t size)
{
    size_t asize;      // 정렬과 header/footer를 반영한 실제 할당 블록 크기
    size_t extendsize; // 맞는 fit이 없을 때 힙을 얼마나 늘릴지 저장
    char *bp;          // 찾거나 새로 만든 블록의 payload 시작 주소

    if (size == 0) // 0바이트 요청이면 할당하지 않고 Null 반환
        return NULL;

    if (size <= DSIZE) // 작은 요청은 최소블록크기(16byte)로 맞춤
        asize = 2 * DSIZE;
    else // header/footer를 포함하고 8바이트 정렬에 맞게 블록 크기를 올림
        asize = DSIZE * ((size + DSIZE + (DSIZE - 1)) / DSIZE);

    if ((bp = first_fit(asize)) != NULL)
    {                     // 앞에서부터 맞는 free block 탐색
        place(bp, asize); // 그 블록 안에 실제로 할당 배치
        return bp;        // 할당된 블록의 페이로드 주소 반환
    }

    // 맞는 블록이 없으면 힙을 확장하고 실패하면 null 반환
    extendsize = MAX(asize, CHUNKSIZE);                 // 요청 크기와 기본 확장 크기 중 더 큰 값만큼 힙을 늘릴 준비
    if ((bp = extend_heap(extendsize / WSIZE)) == NULL) // 힙 확장 시도
        return NULL;                                    // 실패하면 null

    place(bp, asize); // 새로 얻은 프리블록에 요청 크기만큼 배치
    return bp;        // 할당된 블록의 페이로드 주소 반환
}

/*
 * place
 * - 찾은 free block에 요청 크기만큼 배치하고, 남는 공간이 크면 분할
 * 예 ) csize = 32인데 asize = 16인 경우
 */
static void place(void *bp, size_t asize)
{
    size_t csize = GET_SIZE(HDRP(bp)); // 현재 가용블록의 전체 크기 확인
    remove_free(bp);                   // 할당할 block이므로 free list에서 제거

    if ((csize - asize) >= MINFBLOCK)
    {                                  // 남는 공간이 최소 블록 크기 이상이면 분할 가능
        PUT(HDRP(bp), PACK(asize, 1)); // 블록의 크기와 할당여부 표시, 1: allocated
        PUT(FTRP(bp), PACK(asize, 1));

        bp = NEXT_BLKP(bp);                    // 다음 블록(남는 부분)으로 이동
        PUT(HDRP(bp), PACK(csize - asize, 0)); // 남은 부분을 free block header로 기록
        PUT(FTRP(bp), PACK(csize - asize, 0)); // 남은 부분을 free block footer로 기록
        insert_free(bp);
    }
    else
    { // 남는 공간이 너무 작으면 분할하지 않고 블록 전체를 할당
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
    }
}

/*
 * mm_free
 * - 현재 블록을 free로 표시하고, 바로 coalesce를 호출
 */
void mm_free(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp)); // 현재 블록의 전체 크기 확인
    PUT(HDRP(bp), PACK(size, 0));     // 현재 블록 header를 free 상태로 변경
    PUT(FTRP(bp), PACK(size, 0));     // 현재 블록 footer를 free 상태로 변경
    coalesce(bp);                     // 인접한 free block이 있으면 바로 병합
}

/*
 * coalesce
 * 서로 붙어있는 free 블록 합치기
 * case 1: 양옆이 둘 다 사용 중이면 합칠 수 없음
 * case 2: 오른쪽 free면 현재+다음 합침
 * case 3: 왼쪽 free면 이전+현재 합침
 * case 4: 양쪽 다 free면 셋 다 합침
 */
static void *coalesce(void *bp)
{
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp))); // 이전 블록을 찾아 그 블록의 footer에서 alloc bit 확인
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp))); // 다음 블록을 찾아 그 블록의 header에서 alloc bit 확인
    size_t size = GET_SIZE(HDRP(bp));                   // 현재 블록 header에서 블록 크기 확인

    if (prev_alloc && next_alloc)
    { // case 1: 양쪽 다 할당됨
        // 앞뒤 블록이 모두 사용 중이면 병합하지 않고 그대로 반환
        insert_free(bp);
        return bp;
    }
    else if (prev_alloc && !next_alloc)
    {                                          // case 2: 다음 블록만 free
        // 다음 블록 사이즈를 가져와서 현재 블록 크기에 더함
        void *next_bp = NEXT_BLKP(bp);
        remove_free(next_bp);
        size += GET_SIZE(HDRP(next_bp));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    }
    else if (!prev_alloc && next_alloc)
    {                                            // case 3: 이전 블록만 free
        void *prev_bp = PREV_BLKP(bp);
        remove_free(prev_bp);
        size += GET_SIZE(HDRP(prev_bp));   // 이전 free 블록의 크기를 현재 블록 크기에 더함
        PUT(HDRP(prev_bp), PACK(size, 0)); // 병합된 큰 free 블록의 header를 이전 블록 시작에 기록
        PUT(FTRP(bp), PACK(size, 0));            // 병합된 큰 free 블록의 footer를 현재 블록 끝에 기록
        bp = prev_bp;                      // 병합 후 시작점이 이전 블록으로 바뀌므로 bp 이동
 
    }
    else
    { // case 4: 이전, 다음 블록 모두 free
        // 이전, 현재, 다음 free block의 크기를 모두 합침
        void *prev_bp = PREV_BLKP(bp);
        void *next_bp = NEXT_BLKP(bp);
        remove_free(prev_bp);
        remove_free(next_bp);
        size += GET_SIZE(HDRP(prev_bp)) + GET_SIZE(HDRP(next_bp));
        PUT(HDRP(prev_bp), PACK(size, 0)); // 병합된 큰 free block의 header를 이전 블록 시작 위치에 기록
        PUT(FTRP(next_bp), PACK(size, 0)); // 병합된 큰 free block의 footer를 다음 블록 끝 위치에 기록
        bp = prev_bp;                      // 시작점이 이전블록으로 바뀌므로 bp 이동
    }
    insert_free(bp);
    return bp;
}

/*
 * mm_realloc
 * - 기존 ptr을 새 크기 사이즈에 맞게 다시 할당하는 함수
 */
void *mm_realloc(void *ptr, size_t size)
{

    if (ptr == NULL) // 기존 포인터가 없으면 그냥 새로 Malloc
        return mm_malloc(size);
    if (size == 0) // 새 크기가 0이면 기존 블록을 해제하고 null반환
    {
        mm_free(ptr);
        return NULL;
    }

    void *oldptr = ptr; // 기존 블록 주소를 저장
    void *newptr;       // 새로 할당받을 블록 주소
    size_t copySize;    // 몇 바이트를 복사할지 저장

    newptr = mm_malloc(size); // 새 블록 할당
    if (newptr == NULL)
        return NULL;

    copySize = GET_SIZE(HDRP(oldptr)) - DSIZE; // 기존블록의 payload 크기
    if (size < copySize)                       // 더 작은 쪽만 복사
        copySize = size;
    memcpy(newptr, oldptr, copySize); // 기존 블록 데이터를 새 블록으로 copysize 바이트만큼 복사
    mm_free(oldptr);                  // 기존 블록 해제
    return newptr;                    // 새 블록 주소 반환
}

/*
 * first_fit
 * 힙 앞에서부터 순회하다가 free 블록이면서 asize 이상인 첫 블록을 찾으면 반환
 * asize = 요청크기(size)에서 헤더와 푸터까지 정렬요구사항을 반영한 실제 블록 크기
 */
static void *first_fit(size_t asize)
{
    void *bp;

    // 힙을 앞에서부터 epilogue 전까지 한 블록씩 순회
    // 에필로그 헤더는 0이여서 거기서 멈춤
    for (bp = free_listp; bp != NULL; bp = SUCC(bp))
    {
        if (asize <= GET_SIZE(HDRP(bp)))
        { // 현재블록이 free상태이면서 요청크기 이상이면 사용 가능
            return bp;
        }
    }
    return NULL; // 맞는 블록이 없으면 NULL
}

/*
* insert_free
* - 새 가용블록을 free list맨 앞에 삽입
* - LIFO 방식
*/
static void insert_free(void *bp) {
    PRED(bp) = NULL;    // 새 가용 블록의 이전 가용 블록은 없으므로 Null
    SUCC(bp) = free_listp;  // 새 가용 블록의 다음 가용 블록은 기존 리스트의 맨 앞 블록

    if (free_listp != NULL)     // 기존 free_list가 비어있지 않다면
        PRED(free_listp) = bp;  // 기존 맨 앞 블록의 이전 포인터를 새 블록으로 연결

    free_listp = bp;    // free list의 시작 포인터를 새 블록으로 갱신
}

/*
 * remove_free
 * - 현재 free block을 explicit free list에서 제거하는 함수
 */
static void remove_free(void *bp) {
    // 이전 가용 블록이 있으면 이전블록의 Next를 현재 블록의 다음 블록으로 연결
    if (PRED(bp))
        SUCC(PRED(bp)) = SUCC(bp);
    // 이전 가용 블록이 없다면, 현재 블록이 free list의 맨 앞이므로 free list 시작 포인터를 다음 블록으로 갱신
    else
        free_listp = SUCC(bp);
    // 다음 가용 블록이 있으면 다음 블록의 prev를 현재 블록의 이전 블록으로 연결
    if (SUCC(bp))
        PRED(SUCC(bp)) = PRED(bp);
}