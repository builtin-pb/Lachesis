#pragma once
#include <cuda.h>
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>

#define CUDA(call) do { \
    const cudaError_t err_ = (call); \
    if (err_ != cudaSuccess) { \
        std::fprintf(stderr, "%s:%d %s failed (%s)\n", __FILE__, __LINE__, #call, cudaGetErrorString(err_)); \
        std::exit(1); \
    } \
} while (0)
#define DRIVER(call) do { \
    const CUresult err_ = (call); \
    if (err_ != CUDA_SUCCESS) { \
        const char *reason_ = nullptr; \
        cuGetErrorString(err_, &reason_); \
        std::fprintf(stderr, "%s:%d %s failed (%s)\n", __FILE__, __LINE__, #call, reason_ ? reason_ : "driver error"); \
        std::exit(1); \
    } \
} while (0)

// One expected word per sample. Old = prior image, other includes untouched
// output sentinels. Keep controls separate from the rows they calibrate.
struct Count {
    unsigned long long total = 0, stale = 0, other = 0;
    void add(unsigned got, unsigned fresh, unsigned old = 0) {
        ++total;
        stale += got == old;
        other += got != fresh && got != old;
    }
    void print(const char *name, const char *view) const {
        printf("%s %s total=%llu old=%llu other=%llu\n", name, view, total, stale, other);
    }
    bool fired() const { return total && stale == total; }
};
