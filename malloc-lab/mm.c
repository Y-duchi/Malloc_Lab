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
    "team",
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
#define CHUNKSIZE (1 << 12) // 4096byte

#define MAX(x, y) ((x) > (y) ? (x) : (y))                               // MAX 값 반환
#define PACK(size, alloc, prev_alloc) ((size) | (alloc) | ((prev_alloc << 1))) // size와 현재 alloc 비트, 이전 블록 alloc 비트를 header에 함께 저장
#define GET(p) (*(unsigned int *)(p))                                   // 주소 p에 들어있는 헤더/푸터 값을 읽기
#define PUT(p, val) (*(unsigned int *)(p) = (val))                      // 주소 p에 val을 써라
#define GET_SIZE(p) (GET(p) & ~0x7)                                     // 헤더/푸터 값에서 크기 부분만 꺼내라
#define GET_ALLOC(p) (GET(p) & 0x1)                                     // 헤터/푸터 값에서 할당 여부만 꺼내라
#define GET_PREV_ALLOC(p) ((GET(p) & 0x2) >> 1)                         // header에서 이전 블록 alloc 비트만 꺼내기
#define HDRP(bp) ((char *)(bp) - WSIZE)                                 // 헤더 주소 구하기
#define FTRP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)            // 푸터 주소 구하기
#define NEXT_BLKP(bp) ((char *)(bp) + GET_SIZE(((char *)(bp) - WSIZE))) // 다음 블록의 시작 페이로드 찾기
#define PREV_BLKP(bp) ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE))) // 이전 블록의 시작 페이로드 찾기

static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *next_fit(size_t asize);
static void place(void *bp, size_t asize);
static char *heap_listp;
static char *rover; // next fit 검색을 시작할 위치를 기억하는 포인터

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
    PUT(heap_listp + (1 * WSIZE), PACK(DSIZE, 1, 1)); // // prologue header: 현재 alloc=1, 이전도 alloc=1로 표시
    PUT(heap_listp + (2 * WSIZE), PACK(DSIZE, 1, 1)); // prologue footer
    PUT(heap_listp + (3 * WSIZE), PACK(0, 1, 1));     // 힙의 끝을 나타냄, epilogue header
    heap_listp += (2 * WSIZE);                     // 8byte를 옮겨서 payload의 시작주소로 옮김 -> 다른 블록을 찾기 쉬워지기 때문

    if (extend_heap(CHUNKSIZE / WSIZE) == NULL) // 실제로 쓸 수 있는 큰 free block 붙이기
        return -1;
    rover = heap_listp; // next fit 시작 위치 초기화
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

    // 이전 블록 alloc 비트를 가져옴
    size_t prev_alloc = GET_PREV_ALLOC(HDRP(bp));

    PUT(HDRP(bp), PACK(size, 0, prev_alloc));         // 예전 epilogue 자리에 새 free block header 기록
    PUT(FTRP(bp), PACK(size, 0, prev_alloc));         // 새 free block의 맨 끝에 footer 기록
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1, 0)); // 다음 블록의 header 위치에 새 epilogue를 기록, 새로 할당된 free block 이므로 이전 블록할당 여부는 0

    // 앞 블록이 free면 방금 만든 free block과 바로 합친 뒤 그 주소를 반환
    return coalesce(bp);
}

/*
 * mm_malloc
 * - 요청한 크기의 블록을 할당하고, 필요하면 힙을 확장한다
 */
void *mm_malloc(size_t size)
{
    size_t asize; // 정렬과 header/footer를 반영한 실제 할당 블록 크기
    size_t extendsize;  // 맞는 fit이 없을 때 힙을 얼마나 늘릴지 저장
    char *bp;   // 찾거나 새로 만든 블록의 payload 시작 주소

    if (size == 0)
        return NULL;

    asize = ALIGN(size + WSIZE);    // payload + header 4바이트
    if (asize < DSIZE)
        asize = DSIZE;

    if ((bp = next_fit(asize)) != NULL)
    {                       // 앞에서부터 맞는 free block 탐색
        place(bp, asize);   // 그 블록 안에 실제로 할당 배치
        return bp;  // 할당된 블록의 페이로드 주소 반환
    }

    // 맞는 블록이 없으면 힙을 확장하고 실패하면 null 반환
    extendsize = MAX(asize, CHUNKSIZE); // 요청 크기와 기본 확장 크기 중 더 큰 값만큼 힙을 늘릴 준비
    if ((bp = extend_heap(extendsize / WSIZE)) == NULL) // 힙 확장 시도
        return NULL;    // 실패하면 null

    place(bp, asize);   // 새로 얻은 프리블록에 요청 크기만큼 배치
    return bp;  // 할당된 블록의 페이로드 주소 반환

}

/*
* place
* - 찾은 free block에 요청 크기만큼 배치하고, 남는 공간이 크면 분할
* 예 ) csize = 32인데 asize = 16인 경우
*/
static void place(void *bp, size_t asize) {
    size_t csize = GET_SIZE(HDRP(bp));  // 현재 가용블록의 전체 크기 확인
    size_t prev_alloc = GET_PREV_ALLOC(HDRP(bp));

    if ((csize - asize) >= (2 * DSIZE)) {// 남는 공간이 최소 블록 크기 이상이면 분할 가능
        PUT(HDRP(bp), PACK(asize, 1, prev_alloc));  // 블록의 크기와 할당여부 표시, 1: allocated, 헤더만 씀

        void *next_bp = NEXT_BLKP(bp); // 다음 블록(남는 부분)으로 이동
        PUT(HDRP(next_bp), PACK(csize - asize, 0, 1)); // 남은 부분을 free block header로 기록, 앞에 블록은 할당중 : 1
        PUT(FTRP(next_bp), PACK(csize - asize, 0, 1)); // 남은 부분을 free block footer로 기록

        // 내 앞 블록은 가용상태이다
        PUT(HDRP(NEXT_BLKP(next_bp)),
            PACK(GET_SIZE(HDRP(NEXT_BLKP(next_bp))),
            GET_ALLOC(HDRP(NEXT_BLKP(next_bp))),
            0));
    }
    else {  // 남는 공간이 너무 작으면 분할하지 않고 블록 전체를 할당
        PUT(HDRP(bp), PACK(csize, 1, prev_alloc));
        PUT(HDRP(NEXT_BLKP(bp)),
            PACK(GET_SIZE(HDRP(NEXT_BLKP(bp))),
            GET_ALLOC(HDRP(NEXT_BLKP(bp))),
            1));
    }
}

/*
 * mm_free
 * - 현재 블록을 free로 표시하고, 바로 coalesce를 호출
 */
void mm_free(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp)); // 현재 블록의 전체 크기 확인
    size_t prev_alloc = GET_PREV_ALLOC(HDRP(bp));   // 현재 블록 헤더에 저장된 이전 블록 상태 비트 확인
    PUT(HDRP(bp), PACK(size, 0, prev_alloc));     // 현재 블록 header를 free 상태로 변경
    PUT(FTRP(bp), PACK(size, 0, prev_alloc));     // 현재 블록 footer를 free 상태로 변경
    // 다음 블록 header의 prev_alloc 비트를 0으로 갱신
    PUT(HDRP(NEXT_BLKP(bp)), PACK(GET_SIZE(HDRP(NEXT_BLKP(bp))), GET_ALLOC(HDRP(NEXT_BLKP(bp))), 0));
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
    size_t prev_alloc = GET_PREV_ALLOC(HDRP(bp)); // 현재 블록 헤더에서 이전블록 alloc bit 확인
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp))); // 다음 블록을 찾아 그 블록의 header에서 alloc bit 확인
    size_t size = GET_SIZE(HDRP(bp));                   // 현재 블록 header에서 블록 크기 확인

    if (prev_alloc && next_alloc)
    { // case 1: 양쪽 다 할당됨
        // 앞뒤 블록이 모두 사용 중이면 병합하지 않고 그대로 반환
        return bp;
    }
    else if (prev_alloc && !next_alloc)
    {                                          // case 2: 다음 블록만 free
        size += GET_SIZE(HDRP(NEXT_BLKP(bp))); // 다음 블록 사이즈를 가져와서 현재 블록 크기에 더함
        PUT(HDRP(bp), PACK(size, 0, 1));
        PUT(FTRP(bp), PACK(size, 0, 1));
    }
    else if (!prev_alloc && next_alloc)
    {                                            // case 3: 이전 블록만 free
        void *prev_bp = PREV_BLKP(bp);
        size += GET_SIZE(HDRP(prev_bp)); // 이전 free 블록의 크기를 현재 블록 크기에 더함
        PUT(HDRP(prev_bp), PACK(size, 0, GET_PREV_ALLOC(HDRP(prev_bp))));
        PUT(FTRP(bp), PACK(size, 0, GET_PREV_ALLOC(HDRP(prev_bp))));
        bp = prev_bp;
    }
    else
    { // case 4: 이전, 다음 블록 모두 free
        // 이전, 현재, 다음 free block의 크기를 모두 합침
        void *prev_bp = PREV_BLKP(bp);
        void *next_bp = NEXT_BLKP(bp);
        size += GET_SIZE(HDRP(prev_bp)) + GET_SIZE(HDRP(next_bp));
        PUT(HDRP(prev_bp), PACK(size, 0, GET_PREV_ALLOC(HDRP(prev_bp))));
        PUT(FTRP(next_bp), PACK(size, 0, GET_PREV_ALLOC(HDRP(prev_bp))));
        bp = prev_bp;
    }

    PUT(HDRP(NEXT_BLKP(bp)),
        PACK(GET_SIZE(HDRP(NEXT_BLKP(bp))),
             GET_ALLOC(HDRP(NEXT_BLKP(bp))),
             0));

    // rover 가 병합된 블록 내부를 가리키면 병합된 블록 시작으로 보정
    if ((rover > (char *)(bp)) && (rover < NEXT_BLKP(bp)))
        rover = bp;
    return bp;
}

/*
 * mm_realloc
 * - 기존 ptr을 새 크기 사이즈에 맞게 다시 할당하는 함수
 */
void *mm_realloc(void *ptr, size_t size)
{

    if (ptr == NULL)    // 기존 포인터가 없으면 그냥 새로 Malloc
        return mm_malloc(size);
    if (size == 0)      // 새 크기가 0이면 기존 블록을 해제하고 null반환
    {
        mm_free(ptr);
        return NULL;
    }

    
    void *oldptr = ptr;    // 기존 블록 주소를 저장
    void *newptr;   // 새로 할당받을 블록 주소
    size_t copySize;    // 몇 바이트를 복사할지 저장

    newptr = mm_malloc(size);   // 새 블록 할당
    if (newptr == NULL)
        return NULL;

    copySize = GET_SIZE(HDRP(oldptr)) - WSIZE;  // 기존블록의 payload 크기 
    if (size < copySize)    // 더 작은 쪽만 복사
        copySize = size;
    memcpy(newptr, oldptr, copySize);   // 기존 블록 데이터를 새 블록으로 copysize 바이트만큼 복사
    mm_free(oldptr);    // 기존 블록 해제
    return newptr;  //새 블록 주소 반환
}

/*
* Next fit
* - 이전 검색 위치부터 시작해 맞는 가용블록을 찾고, 끝까지 없으면 처음부터 다시 탐색
*/
static void *next_fit(size_t asize){

    char *oldrover = rover;
    // rover부터 heap 끝(epilogue 전)까지 탐색
    for (; GET_SIZE(HDRP(rover)) > 0; rover = NEXT_BLKP(rover)) {
        if (!GET_ALLOC(HDRP(rover)) && (asize <= GET_SIZE(HDRP(rover)))) {
            return rover;
        }
    }

    // 처음부터 oldrover 전까지 다시 탐색
    for (rover = heap_listp; rover < oldrover; rover = NEXT_BLKP(rover)) {
        if (!GET_ALLOC(HDRP(rover)) && (asize <= GET_SIZE(HDRP(rover)))) {
            return rover;
        }
    }
    return NULL;
}

