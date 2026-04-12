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
    ""
};

/* word(4바이트) 또는 double word(8바이트) 정렬 */
#define ALIGNMENT 8

/* size를 ALIGNMENT의 배수 중 가장 가까운 값으로 올림 */
#define ALIGN(size) (((size) + (ALIGNMENT - 1)) & ~0x7)

#define SIZE_T_SIZE (ALIGN(sizeof(size_t)))

#define WSIZE 4 // 워드
#define DSIZE 8 // 더블워드
#define CHUNKSIZE (1<<12)   // 4096byte

#define MAX(x,y) ((x)>(y) ? (x) : (y))  // MAX 값 반환
#define PACK(size, alloc) ((size) | (alloc))    // 헤더/푸터 안에 (블록크기 | 할당 여부)
#define GET(p) (*(unsigned int *)(p))   // 주소 p에 들어있는 헤더/푸터 값을 읽기
#define PUT(p, val) (*(unsigned int *)(p) = (val))  // 주소 p에 val을 써라
#define GET_SIZE(p) (GET(p) & ~0x7) // 헤더/푸터 값에서 크기 부분만 꺼내라
#define GET_ALLOC(p) (GET(p) & 0x1) // 헤터/푸터 값에서 할당 여부만 꺼내라
#define HDRP(bp) ((char *)(bp) - WSIZE) // 헤더 주소 구하기
#define FTRP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)    // 푸터 주소 구하기
#define NEXT_BLKP(bp) ((char *)(bp) + GET_SIZE(((char *)(bp) - WSIZE))) // 다음 블록의 시작 페이로드 찾기
#define PREV_BLKP(bp) ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE))) // 이전 블록의 시작 페이로드 찾기

static char *heap_listp;

/*
 * mm_init
 * - malloc 패키지를 초기화하는 함수
 */
int mm_init(void)
{
    // 4*4 사이즈 공간
    if ((heap_listp = mem_sbrk(4*WSIZE)) == (void *)-1)
        return -1;
    PUT(heap_listp, 0); // 첫 4byte에 0을 넣음, 정렬을 맞추는 용도, alignment padding
    PUT(heap_listp + (1 * WSIZE), PACK(DSIZE, 1));    // heap_listp + 4 위치에 크기8 | 할당1을 넣음 -> 헤더값은 9, prologue header
    PUT(heap_listp + (2 * WSIZE), PACK(DSIZE, 1));  // heap_listp + 8 위치에 크기8 | 할당1을 넣음 -> 푸터값은 9, prologue footer
    PUT(heap_listp + (3 * WSIZE), PACK(0, 1));  // 힙의 끝을 나타냄, epilogue header
    heap_listp += (2 * WSIZE);  // 8byte를 옮겨서 payload의 시작주소로 옮김 -> 다른 블록을 찾기 쉬워지기 때문

    if (extend_heap(CHUNKSIZE/WSIZE) == NULL)   // 실제로 쓸 수 있는 큰 free block 붙이기
        return -1;
    return 0;
}

/*
 * extend_heap
 * - 힙 확장 + 새 빈 블록 생성 + epilogue 갱신 + coalesce
 */
// static : 이 함수 안에서만 사용하겠다
// void * : 새로 만든 가용 블록의 payload 시작주소(bp)를 반환
static void *extend_heap(size_t words) {
    // 새로 만든 블록의 payload 시작 주소
    char *bp;
    // 실제로 힙을 얼마나 늘릴지, byte 단위
    size_t size;

    // 정렬 맞추기. 홀수면 1 더해서 짝수로 맞춤, 짝수라면 그대로 씀
    size = (words % 2) ? (words+1) * WSIZE : words * WSIZE;

    // 힙을 size만큼 늘리고, 새로 확보한 영영의 시작 주소를 bp에 저장, 실패하면 NULL 반환

    if ((long)(bp = mem_sbrk(size)) == -1)
        return NULL;
    PUT(HDRP(bp), PACK(size, 0)); // 예전 epilogue 자리에 새 free block header 기록
    PUT(FTRP(bp), PACK(size, 0)); // 새 free block의 맨 끝에 footer 기록
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1)); // 다음 블록의 header 위치에 새 epilogue를 기록

    // 앞 블록이 free면 방금 만든 free block과 바로 합친 뒤 그 주소를 반환
    return coalesce(bp);
}

/*
 * mm_malloc
 * - brk 포인터를 증가시키는 방식으로 블록을 할당한다.
 *   항상 alignment 배수 크기의 블록을 할당해야 한다.
 */
void *mm_malloc(size_t size)
{
    int newsize = ALIGN(size + SIZE_T_SIZE);
    void *p = mem_sbrk(newsize);
    if (p == (void *)-1)
        return NULL;
    else
    {
        *(size_t *)p = size;
        return (void *)((char *)p + SIZE_T_SIZE);
    }
}

/*
 * mm_free
 * - 현재 블록은 free를 해도 아무 동작도 하지 않는다.
 */
void mm_free(void *ptr)
{
}

/*
* coalesce
* 서로 붙어있는 free 블록 합치기
* case 1: 양옆이 둘 다 사용 중이면 합칠 수 없음
* case 2: 오른쪽 free면 현재+다음 합침
* case 3: 왼쪽 free면 이전+현재 합침
* case 4: 양쪽 다 free면 셋 다 합침
*/
static void *coalesce(void *bp) {
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp))); // 이전 블록을 찾아 그 블록의 footer에서 alloc bit 확인
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp))); // 다음 블록을 찾아 그 블록의 header에서 alloc bit 확인
    size_t size = GET_SIZE(HDRP(bp));                   // 현재 블록 header에서 블록 크기 확인

    if (prev_alloc && next_alloc) { // case 1: 양쪽 다 할당됨
        // 앞뒤 블록이 모두 사용 중이면 병합하지 않고 그대로 반환
        return bp;
    }
    else if (prev_alloc && !next_alloc) {   // case 2: 다음 블록만 free
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));  // 다음 블록 사이즈를 가져와서 현재 블록 크기에 더함
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    }
    else if (!prev_alloc && next_alloc) {    // case 3: 이전 블록만 free
        size += GET_SIZE(HDRP(PREV_BLKP(bp))); // 이전 free 블록의 크기를 현재 블록 크기에 더함
        PUT(FTRP(bp), PACK(size, 0));          // 병합된 큰 free 블록의 footer를 현재 블록 끝에 기록
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0)); // 병합된 큰 free 블록의 header를 이전 블록 시작에 기록
        bp = PREV_BLKP(bp);                      // 병합 후 시작점이 이전 블록으로 바뀌므로 bp 이동
    }
    else {  // case 4: 이전, 다음 블록 모두 free
        // 이전, 현재, 다음 free block의 크기를 모두 합침
        size += GET_SIZE(HDRP(PREV_BLKP(bp))) + GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0)); // 병합된 큰 free block의 header를 이전 블록 시작 위치에 기록
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0)); // 병합된 큰 free block의 footer를 다음 블록 끝 위치에 기록
        bp = PREV_BLKP(bp); // 시작점이 이전블록으로 바뀌므로 bp 이동

    }
    return bp;

}

/*
 * mm_realloc
 * - mm_malloc과 mm_free를 이용하는 단순한 방식으로 구현되어 있다.
 */
void *mm_realloc(void *ptr, size_t size)
{
    void *oldptr = ptr;
    void *newptr;
    size_t copySize;

    newptr = mm_malloc(size);
    if (newptr == NULL)
        return NULL;
    copySize = *(size_t *)((char *)oldptr - SIZE_T_SIZE);
    if (size < copySize)
        copySize = size;
    memcpy(newptr, oldptr, copySize);
    mm_free(oldptr);
    return newptr;
}