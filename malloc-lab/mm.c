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
#define LISTLIMIT 16     // free block을 크기별로 나눠 담을 segregated list의 개수를 정한다
#define SEARCHLIMIT 8     // free list를 끝까지 다 보지 않고 앞쪽 후보 몇 개만 살펴볼지 정한다

static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *first_fit(size_t asize);
static void place(void *bp, size_t asize);
static void insert_free(void *bp);
static void remove_free(void *bp);
static int get_list_index(size_t size);
static size_t realloc_asize(size_t size);
static void place_realloc(void *bp, size_t asize, size_t csize, int need_coalesce);

static char *heap_listp;    // 힙 리스트
static void *seg_free_lists[LISTLIMIT];    // explicit 가용 리스트

/*
 * get_list_index
 * - 블록 크기를 받아서 어느 segregated free list에 넣을지 결정한다
 * - 작은 블록은 앞쪽 리스트에, 큰 블록은 뒤쪽 리스트에 들어가도록 크기 클래스를 나눈다
 */
static int get_list_index(size_t size)
{
    int index = 0;  // 몇 번째 segregated list에 넣을지 저장할 인덱스를 0부터 시작한다
    size_t limit = 16;  // 가장 작은 클래스의 기준 크기를 16바이트로 시작한다

    while (index < LISTLIMIT - 1 && size > limit)   // 블록 크기가 현재 클래스 기준보다 크면 더 큰 클래스 쪽으로 이동한다
    {
        limit <<= 1;    // 다음 클래스 기준은 이전 기준의 두 배로 키운다
        index++;        // 한 단계 더 큰 리스트 인덱스로 이동한다
    }

    return index;   // 최종적으로 결정된 리스트 인덱스를 반환한다
}

/*
 * realloc_asize
 * - 요청한 payload 크기를 실제 할당 블록 크기(asize)로 변환한다
 * - 정렬, header/footer, 그리고 일부 trace에 맞춘 크기 보정 heuristic까지 한 번에 처리한다
 */
static size_t realloc_asize(size_t size)
{
    size_t asize; // realloc에서도 malloc과 똑같은 기준으로 실제 블록 크기를 계산하려고 변수를 만든다
    size_t rounded = 16; // heuristic으로 올려볼 다음 payload 크기 후보를 16부터 시작한다

    if (size <= DSIZE) // 요청 payload가 아주 작으면 최소 블록 크기인 16바이트로 맞춘다
        asize = 2 * DSIZE; // header와 footer까지 포함한 최소 할당 단위를 저장한다
    else // 요청 크기가 더 크면 정렬과 header/footer를 반영해서 올림 계산을 한다
    {
        while (rounded < size) // 현재 요청 payload 이상이 되는 첫 번째 2의 거듭제곱 payload 크기를 찾을 때까지 키운다
            rounded <<= 1; // 다음 후보 payload 크기를 두 배로 키워서 16, 32, 64, 128 식으로 올린다

        if (rounded - size <= rounded >> 3) // 다음 2의 거듭제곱 payload까지 차이가 12.5% 이하면
            size = rounded; // binary trace처럼 곧바로 더 큰 payload 요청으로 이어지는 크기는 미리 그 클래스에 맞춘다

        asize = DSIZE * ((size + DSIZE + (DSIZE - 1)) / DSIZE); // 보정된 payload 기준으로 8바이트 배수의 실제 블록 크기를 만든다
    }

    return asize; // 계산이 끝난 실제 블록 크기를 호출한 쪽으로 돌려준다
}

/*
 * place_realloc
 * - realloc이 이미 확보한 공간 안에서 블록을 다시 배치할 때 사용한다
 * - 앞쪽은 allocated 블록으로 만들고, 남는 공간이 충분하면 뒤쪽을 free block으로 분할한다
 */
static void place_realloc(void *bp, size_t asize, size_t csize, int need_coalesce)
{
    size_t remain = csize - asize; // 현재 확보한 전체 공간에서 realloc이 실제로 쓰고 남는 크기를 계산한다

    if (remain >= MINFBLOCK) // 남는 공간이 free block으로 독립할 만큼 충분한지 확인한다
    {
        void *next_bp; // 잘라낸 뒤 뒤쪽에 생기는 새 free block의 payload 시작 주소를 담을 변수를 만든다

        PUT(HDRP(bp), PACK(asize, 1)); // 앞쪽 블록을 요청한 크기의 allocated block으로 다시 기록한다
        PUT(FTRP(bp), PACK(asize, 1)); // 앞쪽 allocated block의 footer도 같은 크기와 alloc 비트로 기록한다

        next_bp = NEXT_BLKP(bp); // 앞쪽 블록 바로 다음 위치를 새 free block의 시작 주소로 잡는다
        PUT(HDRP(next_bp), PACK(remain, 0)); // 뒤쪽 남는 공간의 header를 free 상태로 기록한다
        PUT(FTRP(next_bp), PACK(remain, 0)); // 뒤쪽 남는 공간의 footer도 free 상태로 기록한다

        if (need_coalesce) // 방금 만든 free block 옆에 기존 free block이 붙어 있을 가능성이 있으면
            coalesce(next_bp); // 즉시 coalesce해서 인접 free block을 하나로 합친다
        else // 옆 블록이 free가 아닐 것이 확실하면
            insert_free(next_bp); // explicit free list에 바로 넣어서 재사용 가능하게 만든다
    }
    else // 남는 공간이 너무 작으면 쪼개지 않고 전부 할당 블록으로 유지한다
    {
        PUT(HDRP(bp), PACK(csize, 1)); // 블록 전체 크기를 유지한 채 allocated block으로 기록한다
        PUT(FTRP(bp), PACK(csize, 1)); // footer도 전체 크기를 유지한 채 allocated 상태로 기록한다
    }
}

/*
 * mm_init
 * - malloc 패키지를 초기화하는 함수
 */
int mm_init(void)
{
    int i;  // segregated list의 모든 head를 초기화하려고 반복문 변수를 만든다

    // 4*4 사이즈 공간
    if ((heap_listp = mem_sbrk(4 * WSIZE)) == (void *)-1)
        return -1;
    PUT(heap_listp, 0);                            // 첫 4byte에 0을 넣음, 정렬을 맞추는 용도, alignment padding
    PUT(heap_listp + (1 * WSIZE), PACK(DSIZE, 1)); // heap_listp + 4 위치에 크기8 | 할당1을 넣음 -> 헤더값은 9, prologue header
    PUT(heap_listp + (2 * WSIZE), PACK(DSIZE, 1)); // heap_listp + 8 위치에 크기8 | 할당1을 넣음 -> 푸터값은 9, prologue footer
    PUT(heap_listp + (3 * WSIZE), PACK(0, 1));     // 힙의 끝을 나타냄, epilogue header
    heap_listp += (2 * WSIZE);                     // 8byte를 옮겨서 payload의 시작주소로 옮김 -> 다른 블록을 찾기 쉬워지기 때문

    for (i = 0; i < LISTLIMIT; i++)             // 각 크기 클래스의 free list head를 처음에는 전부 비운다
        seg_free_lists[i] = NULL;               // 아직 어떤 free block도 없으므로 NULL로 초기화한다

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

    asize = realloc_asize(size); // malloc도 realloc과 같은 크기 보정 규칙을 써야 free block 재사용 패턴이 맞아진다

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
    size_t asize; // 요청 payload를 header/footer와 정렬까지 반영한 실제 블록 크기로 바꿔 담는다
    size_t oldsize; // 현재 ptr이 가리키는 블록의 전체 크기를 저장한다
    size_t copySize; // 마지막 fallback 경로에서 몇 바이트를 복사할지 저장한다
    void *prev_bp; // 현재 블록 바로 앞 블록의 payload 시작 주소를 저장한다
    void *next_bp; // 현재 블록 바로 뒤 블록의 payload 시작 주소를 저장한다
    size_t prev_alloc; // 이전 블록이 할당 상태인지 free 상태인지 저장한다
    size_t next_alloc; // 다음 블록이 할당 상태인지 free 상태인지 저장한다
    size_t total_size; // 현재 블록과 이웃 free block을 합쳤을 때 총 몇 바이트가 되는지 저장한다

    if (ptr == NULL) // 기존 포인터가 없으면 그냥 새로 Malloc
        return mm_malloc(size);
    if (size == 0) // 새 크기가 0이면 기존 블록을 해제하고 null반환
    {
        mm_free(ptr);
        return NULL;
    }

    asize = realloc_asize(size); // realloc이 목표로 해야 하는 실제 블록 크기를 먼저 계산한다
    oldsize = GET_SIZE(HDRP(ptr)); // 현재 블록이 지금 몇 바이트짜리인지 header에서 읽어온다

    if (asize <= oldsize) // 요청 크기가 지금 블록 안에 이미 들어가면
    {
        place_realloc(ptr, asize, oldsize, 1); // 필요한 만큼만 쓰고 남는 부분은 free block으로 잘라서 재활용한다
        return ptr; // 주소를 옮길 필요가 없으므로 기존 포인터를 그대로 반환한다
    }

    prev_bp = PREV_BLKP(ptr); // 이전 블록의 시작 주소를 미리 구해둔다
    next_bp = NEXT_BLKP(ptr); // 다음 블록의 시작 주소도 미리 구해둔다
    prev_alloc = GET_ALLOC(FTRP(prev_bp)); // 이전 블록 footer에서 alloc 비트를 읽어서 사용 중인지 확인한다
    next_alloc = GET_ALLOC(HDRP(next_bp)); // 다음 블록 header에서 alloc 비트를 읽어서 사용 중인지 확인한다

    if (!next_alloc) // 다음 블록이 free면 현재 블록을 오른쪽으로 늘릴 수 있는지 먼저 본다
    {
        total_size = oldsize + GET_SIZE(HDRP(next_bp)); // 현재 블록과 다음 free block을 합친 총 크기를 계산한다

        if (total_size >= asize) // 둘을 합치면 요청 크기를 만족할 수 있으면
        {
            remove_free(next_bp); // 다음 free block을 explicit free list에서 먼저 제거한다
            place_realloc(ptr, asize, total_size, 0); // 현재 자리에서 블록을 키우고 남는 부분만 뒤에 free block으로 남긴다
            return ptr; // 데이터를 복사하지 않아도 되므로 기존 포인터를 그대로 반환한다
        }
    }

    if (!prev_alloc) // 이전 블록이 free면 현재 블록을 왼쪽으로 당겨서 키울 수 있는지 본다
    {
        total_size = oldsize + GET_SIZE(HDRP(prev_bp)); // 이전 free block과 현재 블록을 합친 총 크기를 계산한다

        if (total_size >= asize) // 둘을 합치면 요청 크기를 만족할 수 있으면
        {
            copySize = oldsize - DSIZE; // 기존 payload 전체를 그대로 옮기기 위해 복사할 바이트 수를 계산한다
            remove_free(prev_bp); // 이전 free block을 explicit free list에서 먼저 제거한다
            memmove(prev_bp, ptr, copySize); // 겹치는 영역까지 안전하게 처리하려고 memcpy 대신 memmove로 데이터를 왼쪽으로 옮긴다
            place_realloc(prev_bp, asize, total_size, 0); // 이전 블록 시작점 기준으로 새 allocated block을 만들고 남는 공간은 분할한다
            return prev_bp; // 블록 시작 위치가 이전 블록으로 바뀌었으므로 새 포인터를 반환한다
        }
    }

    if (!prev_alloc && !next_alloc) // 양옆이 모두 free면 세 블록을 한 번에 합쳐서 커질 수 있는지 본다
    {
        total_size = oldsize + GET_SIZE(HDRP(prev_bp)) + GET_SIZE(HDRP(next_bp)); // 이전+현재+다음 세 블록의 총 크기를 계산한다

        if (total_size >= asize) // 세 블록을 합치면 요청 크기를 만족할 수 있으면
        {
            copySize = oldsize - DSIZE; // 기존 payload 전체를 안전하게 옮기기 위해 복사 크기를 계산한다
            remove_free(prev_bp); // 이전 free block을 free list에서 제거한다
            remove_free(next_bp); // 다음 free block도 free list에서 제거한다
            memmove(prev_bp, ptr, copySize); // 데이터가 겹칠 수 있으므로 memmove로 이전 블록 시작점까지 당겨 복사한다
            place_realloc(prev_bp, asize, total_size, 0); // 세 블록을 합친 공간에서 앞쪽을 allocated로 쓰고 남는 부분은 free로 남긴다
            return prev_bp; // 시작 주소가 이전 블록으로 바뀌므로 그 주소를 반환한다
        }
    }

    if (GET_SIZE(HDRP(next_bp)) == 0) // 현재 블록이 epilogue 바로 앞이면 힙을 더 늘려서 제자리 확장을 시도해본다
    {
        size_t extend_size = MAX(asize - oldsize, CHUNKSIZE); // 부족한 만큼과 기본 확장 크기 중 더 큰 값으로 힙 확장량을 정한다

        if (extend_heap(extend_size / WSIZE) != NULL) // 힙 확장에 성공하면 새 free block이 현재 블록 뒤에 붙는다
        {
            next_bp = NEXT_BLKP(ptr); // 힙이 늘어난 뒤의 다음 블록 주소를 다시 계산한다

            if (!GET_ALLOC(HDRP(next_bp))) // 확장 뒤 다음 블록이 free 상태인지 확인한다
            {
                total_size = oldsize + GET_SIZE(HDRP(next_bp)); // 현재 블록과 새로 붙은 free block의 총 크기를 계산한다

                if (total_size >= asize) // 이제는 요청 크기를 만족할 수 있으면
                {
                    remove_free(next_bp); // 새로 생긴 free block을 리스트에서 빼고
                    place_realloc(ptr, asize, total_size, 0); // 현재 자리에서 바로 블록을 키운다
                    return ptr; // 주소가 바뀌지 않았으므로 기존 포인터를 반환한다
                }
            }
        }
    }

    void *oldptr = ptr; // 기존 블록 주소를 저장
    void *newptr;       // 새로 할당받을 블록 주소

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
    int index = get_list_index(asize);  // 요청 크기에 맞는 시작 segregated list 인덱스를 먼저 계산한다

    while (index < LISTLIMIT)   // 시작 클래스부터 더 큰 클래스들까지 차례대로 확인한다
    {
        void *bp = seg_free_lists[index];   // 현재 크기 클래스의 free list 맨 앞 블록부터 탐색을 시작한다
        void *best_bp = NULL;               // 현재 클래스 안에서 가장 잘 맞는 후보 블록을 저장할 포인터를 만든다
        size_t best_size = (size_t)-1;      // 현재 클래스 안에서 가장 잘 맞는 후보 크기를 큰 값으로 초기화한다
        int searched = 0;                   // 현재 클래스에서 몇 개의 usable 후보를 봤는지 세기 위한 변수를 만든다

        // 힙을 앞에서부터 epilogue 전까지 한 블록씩 순회
        // 에필로그 헤더는 0이여서 거기서 멈춤
        for (; bp != NULL; bp = SUCC(bp))
        {
            size_t bsize = GET_SIZE(HDRP(bp));  // 현재 보고 있는 free block의 전체 크기를 읽어온다

            if (asize <= bsize)
            { // 현재블록이 free상태이면서 요청크기 이상이면 사용 가능
                searched++; // 실제로 쓸 수 있는 후보를 하나 찾았으니 탐색한 후보 수를 1 증가시킨다

                if (bsize == asize) // 요청 크기와 딱 맞는 블록을 찾으면 더 볼 필요가 없다
                    return bp;      // 내부 단편화가 0이므로 즉시 그 블록을 반환한다

                if (bsize < best_size)  // 지금 본 블록이 기존 후보보다 더 작고 더 잘 맞으면
                {
                    best_bp = bp;   // 현재 블록을 새로운 최적 후보로 저장한다
                    best_size = bsize;  // 최적 후보의 크기도 함께 갱신한다
                }

                if (searched >= SEARCHLIMIT) // 후보를 너무 많이 보면 throughput이 떨어지니 적당한 지점에서 멈춘다
                    break;   // 지금까지 모은 후보 중 가장 잘 맞는 블록으로 결정하고 탐색을 끝낸다
            }
        }

        if (best_bp != NULL)   // 현재 클래스 안에서 이미 쓸 만한 후보를 찾았다면
            return best_bp;    // 더 큰 클래스는 볼 필요 없이 그 후보를 반환한다

        index++;   // 현재 클래스에서 못 찾았으면 한 단계 더 큰 클래스의 free list로 이동한다
    }
    return NULL; // 끝까지 다 봤는데도 맞는 블록이 없으면 NULL을 반환한다
}

/*
* insert_free
* - 새 가용블록을 free list맨 앞에 삽입
* - LIFO 방식
*/
static void insert_free(void *bp) {
    int index = get_list_index(GET_SIZE(HDRP(bp)));    // 이 free block 크기에 맞는 segregated list 인덱스를 계산한다

    PRED(bp) = NULL;    // 새 가용 블록의 이전 가용 블록은 없으므로 Null
    SUCC(bp) = seg_free_lists[index];  // 새 가용 블록의 다음 가용 블록은 해당 클래스 리스트의 기존 맨 앞 블록이다

    if (seg_free_lists[index] != NULL)     // 해당 클래스 free list가 비어있지 않다면
        PRED(seg_free_lists[index]) = bp;  // 기존 맨 앞 블록의 이전 포인터를 새 블록으로 연결한다

    seg_free_lists[index] = bp;    // 해당 크기 클래스 free list의 시작 포인터를 새 블록으로 갱신한다
}

/*
 * remove_free
 * - 현재 free block을 explicit free list에서 제거하는 함수
 */
static void remove_free(void *bp) {
    int index = get_list_index(GET_SIZE(HDRP(bp)));    // 제거할 free block이 들어있는 크기 클래스 인덱스를 계산한다

    // 이전 가용 블록이 있으면 이전블록의 Next를 현재 블록의 다음 블록으로 연결
    if (PRED(bp))
        SUCC(PRED(bp)) = SUCC(bp);
    // 이전 가용 블록이 없다면, 현재 블록이 free list의 맨 앞이므로 free list 시작 포인터를 다음 블록으로 갱신
    else
        seg_free_lists[index] = SUCC(bp);
    // 다음 가용 블록이 있으면 다음 블록의 prev를 현재 블록의 이전 블록으로 연결
    if (SUCC(bp))
        PRED(SUCC(bp)) = PRED(bp);
}
