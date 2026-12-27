#pragma once
#include "../ours/common.cuh"
#include <cstdint>
#include <numeric>

// A pair of VMM allocations. The same VA for each semaphore on both devices.
// Keep the full 16 MiB workspace even for short calls.
constexpr size_t SEM = 16u << 20;
constexpr unsigned blocks = 32, threads = 512;
constexpr size_t flags = blocks * 128;

struct Pair {
    int dev[2];
    cudaStream_t st[2];
    CUdeviceptr own[2], group;
    size_t bytes;
    CUmemGenericAllocationHandle mem[2], mc;

    Pair(int a, int b) : dev{a,b} {
        if (a == b) { fprintf(stderr, "need two different devices\n"); exit(1); }
        DRIVER(cuInit(0));
        CUmulticastObjectProp p{};
        p.numDevices = 2;
        p.size = SEM + flags;
        CUmemAllocationProp alloc[2]{};
        CUmemAccessDesc access[2]{};
        size_t grain;
        DRIVER(cuMulticastGetGranularity(&grain, &p, CU_MULTICAST_GRANULARITY_MINIMUM));
        for (int i : {0,1}) {
            CUDA(cudaSetDevice(dev[i]));
            CUDA(cudaStreamCreateWithFlags(st+i, cudaStreamNonBlocking));
            cudaDeviceProp prop;
            CUDA(cudaGetDeviceProperties(&prop, dev[i]));
            int atomic, multi;
            CUDA(cudaDeviceGetP2PAttribute(&atomic, cudaDevP2PAttrNativeAtomicSupported, dev[i], dev[1-i]));
            DRIVER(cuDeviceGetAttribute(&multi, CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED, dev[i]));
            printf("rank %d GPU %d %s %x:%02x:%02x nativeAtomic=%d multicast=%d\n",
                   i, dev[i], prop.name, prop.pciDomainID, prop.pciBusID, prop.pciDeviceID, atomic, multi);
            if (!atomic || !multi) { fprintf(stderr, "unsupported pair\n"); exit(1); }
            alloc[i].type = CU_MEM_ALLOCATION_TYPE_PINNED;
            alloc[i].location = {CU_MEM_LOCATION_TYPE_DEVICE, dev[i]};
            access[i].location = alloc[i].location;
            access[i].flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE;
            size_t g;
            DRIVER(cuMemGetAllocationGranularity(&g, &alloc[i], CU_MEM_ALLOC_GRANULARITY_MINIMUM));
            grain = std::lcm(grain, g);
        }
        p.size = bytes = (p.size + grain-1) / grain * grain;
        DRIVER(cuMulticastCreate(&mc, &p));
        for (int d : dev) DRIVER(cuMulticastAddDevice(mc, d));
        auto map = [&](CUdeviceptr &va, CUmemGenericAllocationHandle h) {
            DRIVER(cuMemAddressReserve(&va, bytes, grain, 0, 0));
            DRIVER(cuMemMap(va, bytes, 0, h, 0));
            DRIVER(cuMemSetAccess(va, bytes, access, 2));
        };
        for (int i : {0,1}) {
            CUDA(cudaSetDevice(dev[i]));
            DRIVER(cuMemCreate(mem+i, bytes, alloc+i, 0));
            map(own[i], mem[i]);
            DRIVER(cuMulticastBindMem(mc, 0, mem[i], 0, bytes, 0));
        }
        map(group, mc);
        printf("mapped %zu bytes per rank\n", bytes);
    }
    void sync() {
        for (int i : {0,1}) {
            CUDA(cudaSetDevice(dev[i]));
            CUDA(cudaStreamSynchronize(st[i]));
        }
    }
    ~Pair() {
        sync();
        for (CUdeviceptr va : {group, own[0], own[1]}) {
            DRIVER(cuMemUnmap(va, bytes));
            DRIVER(cuMemAddressFree(va, bytes));
        }
        for (int i : {0,1}) {
            CUDA(cudaSetDevice(dev[i]));
            DRIVER(cuMulticastUnbind(mc, dev[i], 0, bytes));
            DRIVER(cuMemRelease(mem[i]));
            CUDA(cudaStreamDestroy(st[i]));
        }
        DRIVER(cuMemRelease(mc));
    }
};
