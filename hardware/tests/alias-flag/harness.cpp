// harness CUBIN PLAN one|two WRITER_GPU READER_GPU SEED
// Runs probe.cu's rows, the writer's kernel and the reader's at once: on two GPUs or one, from one process or from two that
// share memory by exported handles, as the ranks of a multi-GPU job do. Every memory is mapped at three addresses: A, 2^45 and
// up; B, 2^46 and up; both the same numbers in each process; and C, wherever the driver puts it.
// Plan: NAME WRITER READER DATAHOME FLAGHOME WRITERMAPS READERMAPS PRIME LEVER SPIN LAUNCHES; homes w or r; maps two letters,
// the data's and the flag's. The rows between two blank lines alternate launch by launch. READER "-": one kernel does both.
#include "driver.hpp"
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <sstream>
#include <pthread.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>

using u32 = std::uint32_t; using u64 = std::uint64_t;
enum { DW, DR, FW, FR, GATE, NW, NR, MEMS };              // data, flags and other lines at each home; the meeting place
constexpr u32 EPOCHS = 64, LANES = 32, MAXROWS = 64;
constexpr std::size_t ARENA = 128ull * EPOCHS * 4096, NOISE = 1ull << 28;
struct Args { CUdeviceptr data, flag, rdata, rflag, gate, flood, out, rout; u32 round, epochs, prime, lever, spin, seed; };
struct Out { u32 checked, stale, odd, timeouts, waited, primebad, torn, sm; u64 cycles, slowest; u32 under[4]; };
struct Sum { u64 checked, stale, odd, timeouts, waited, primebad, torn, missed, cycles, steps, slowest, lost, slots, under[3]; double lat[3]; };
struct Row { std::string name, kernel[2], maps[2]; int home[2]; u32 prime, lever, spin, launches; };
struct Shared { pthread_barrier_t meet; Sum sum[2][MAXROWS]; pid_t kid[2]; };
static Shared* sh; static bool two; static int channel[2][2];

static std::size_t sizeOf(int m) { return m == NW || m == NR ? NOISE : ARENA; }
static int homeOf(int m) { return m == DR || m == FR || m == NR; }

struct Side {
    int who; CUdevice dev{}; CUcontext ctx{}; CUmodule mod{}; CUstream stream{}; CUevent done{};
    CUdeviceptr at[3][MEMS]{}, out{}; int sms{}, shared{}; std::vector<Out> host; bool ran{};
    void use() const { CUDA(cuCtxSetCurrent(ctx)); }
};

static void sendFd(int to, int fd) {
    char b = 'f', c[CMSG_SPACE(sizeof fd)]{}; iovec io{&b, 1}; msghdr m{}; m.msg_iov = &io; m.msg_iovlen = 1; m.msg_control = c; m.msg_controllen = sizeof c;
    auto* h = CMSG_FIRSTHDR(&m); h->cmsg_len = CMSG_LEN(sizeof fd); h->cmsg_level = SOL_SOCKET; h->cmsg_type = SCM_RIGHTS;
    std::memcpy(CMSG_DATA(h), &fd, sizeof fd); if (sendmsg(channel[to][1], &m, 0) != 1) { perror("sendmsg"); std::_Exit(1); }
}
static int recvFd(int me) {
    char b, c[CMSG_SPACE(sizeof(int))]; iovec io{&b, 1}; msghdr m{}; m.msg_iov = &io; m.msg_iovlen = 1; m.msg_control = c; m.msg_controllen = sizeof c;
    if (recvmsg(channel[me][0], &m, 0) != 1) { perror("recvmsg"); std::_Exit(1); }
    int fd; std::memcpy(&fd, CMSG_DATA(CMSG_FIRSTHDR(&m)), sizeof fd); return fd;
}
static void meet() { if (two) pthread_barrier_wait(&sh->meet); }

static void open(Side& s, int gpu, const char* cubin) {
    CUDA(cuInit(0)); CUDA(cuDeviceGet(&s.dev, gpu)); CUDA(cuDevicePrimaryCtxRetain(&s.ctx, s.dev)); s.use();
    CUDA(cuModuleLoad(&s.mod, cubin)); CUDA(cuStreamCreate(&s.stream, CU_STREAM_NON_BLOCKING)); CUDA(cuEventCreate(&s.done, CU_EVENT_DISABLE_TIMING));
    CUDA(cuDeviceGetAttribute(&s.sms, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, s.dev));
    CUDA(cuDeviceGetAttribute(&s.shared, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, s.dev));
    s.host.resize(2 * 128 * LANES); CUDA(cuMemAlloc(&s.out, s.host.size() * sizeof(Out)));
}
// The home's side creates a memory; every process maps it.
static void map(std::vector<Side*>& sides) {
    for (int m = 0; m < MEMS; ++m) {
        CUmemGenericAllocationHandle h{}; Side* home = nullptr; for (auto* s : sides) if (s->who == homeOf(m)) home = s;
        if (home) {
            home->use(); CUmemAllocationProp p{}; p.type = CU_MEM_ALLOCATION_TYPE_PINNED; p.requestedHandleTypes = CU_MEM_HANDLE_TYPE_POSIX_FILE_DESCRIPTOR;
            p.location = {CU_MEM_LOCATION_TYPE_DEVICE, home->dev}; CUDA(cuMemCreate(&h, sizeOf(m), &p, 0));
        }
        if (two) {
            const int me = sides[0]->who;
            if (home) { int fd; CUDA(cuMemExportToShareableHandle(&fd, h, CU_MEM_HANDLE_TYPE_POSIX_FILE_DESCRIPTOR, 0)); sendFd(!me, fd); close(fd); }
            else { int fd = recvFd(me); CUDA(cuMemImportFromShareableHandle(&h, reinterpret_cast<void*>(std::uintptr_t(fd)), CU_MEM_HANDLE_TYPE_POSIX_FILE_DESCRIPTOR)); close(fd); }
            if (me && !m) { CUdeviceptr q; CUDA(cuMemAddressReserve(&q, 7ull << 30, 0, 0, 0)); }   // two ranks never have one history
        }
        for (int k = 0; k < 3; ++k) {
            const CUdeviceptr want = k < 2 ? (1ull << (45 + k)) + (u64(m) << 32) : 0; CUdeviceptr p{};
            CUDA(cuMemAddressReserve(&p, 1ull << 30, 0, want, 0));       // whole GiB: a smaller one is moved into a chunk already begun
            if (want && p != want) { std::cerr << "address " << std::hex << want << " is not free\n"; std::_Exit(2); }
            CUDA(cuMemMap(p, sizeOf(m), 0, h, 0)); std::vector<CUmemAccessDesc> d;
            for (auto* s : sides) if (d.empty() || s->dev != sides[0]->dev) { CUmemAccessDesc a{}; a.location = {CU_MEM_LOCATION_TYPE_DEVICE, s->dev}; a.flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE; d.push_back(a); }
            CUDA(cuMemSetAccess(p, sizeOf(m), d.data(), d.size()));
            for (auto* s : sides) s->at[k][m] = p;
        }
        CUDA(cuMemRelease(h));
    }
    for (auto* s : sides) {
        std::ostringstream o; o << "map " << "wr"[s->who] << std::hex; for (int m : {DW, DR, FW, FR}) o << ' ' << s->at[0][m] << '/' << s->at[1][m] << '/' << s->at[2][m];
        std::cout << o.str() << std::endl;
    }
}

static void drive(std::vector<Side*>& sides, std::vector<Row>& rows, u32 seed, bool oneGpu) {
    u32 round = 1000; const bool lead = sides[0]->who == 0;
    for (auto* s : sides) { s->use(); CUDA(cuMemsetD8(s->at[0][s->who ? NR : NW], 0, NOISE)); if (!s->who) CUDA(cuMemsetD8(s->at[0][GATE], 0, ARENA)); CUDA(cuCtxSynchronize()); }
    for (std::size_t first = 0, last; first < rows.size(); first = last) {
        last = first; while (last < rows.size() && !rows[last].name.empty()) ++last;
        if (last - first > MAXROWS) { std::cerr << "group too long\n"; std::_Exit(2); }
        if (lead) std::memset(sh->sum, 0, sizeof sh->sum);
        // Each kernel once with no trials: the driver loads code at a kernel's first launch and then holds back a second kernel.
        for (std::size_t i = first; i < last; ++i) for (auto* s : sides) if (rows[i].kernel[s->who] != "-") {
            s->use(); CUfunction f; CUDA(cuModuleGetFunction(&f, s->mod, rows[i].kernel[s->who].c_str())); int fixed; CUDA(cuFuncGetAttribute(&fixed, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, f));
            CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, s->shared - fixed));
            Args a{}; a.out = a.rout = s->out; a.gate = a.data = s->at[0][GATE]; void* args[]{&a};
            CUDA(cuLaunchKernel(f, 1, 1, 1, 256, 1, 1, s->shared - fixed, s->stream, args, nullptr)); CUDA(cuStreamSynchronize(s->stream));
        }
        meet(); const auto begin = std::chrono::steady_clock::now();
        for (u32 l = 0; last > first && l < rows[first].launches; ++l) for (std::size_t i = first; i < last; ++i) {
            const Row& row = rows[i]; ++round;
            const char kind = row.kernel[0][0] == 'p' ? 'o' : row.kernel[0][0]; const int dm = row.home[0] ? DR : DW, fm = row.home[1] ? FR : FW;
            const bool alone = row.kernel[1] == "-";
            const u32 grid = kind == 'l' ? 2 : kind == 't' ? 1 + (row.lever & 127) : oneGpu && !alone ? 64 : 128;
            const u32 threads = kind == 'b' ? 64 : kind == 't' || kind == 'l' ? 32 : 256;
            for (auto* s : sides) {
                s->use(); s->ran = row.kernel[s->who] != "-";
                if (s->who == row.home[0]) CUDA(cuMemsetD32(s->at[0][dm], kind == 'a' ? 0 : round - 1, ARENA / 4));
                if (s->who == row.home[1]) CUDA(cuMemsetD32(s->at[0][fm], round - 1, ARENA / 4));
                CUDA(cuMemsetD8(s->out, 0, s->host.size() * sizeof(Out))); CUDA(cuCtxSynchronize());
            }
            meet();
            for (auto* s : sides) if (s->ran) {
                s->use(); CUfunction f; CUDA(cuModuleGetFunction(&f, s->mod, row.kernel[s->who].c_str()));
                auto addr = [&](int w, int part) { return s->at[row.maps[w][part] - 'A'][part ? fm : dm]; };
                Args a{addr(0, 0), addr(0, 1), addr(1, 0), addr(1, 1), s->at[0][GATE], s->at[0][row.home[0] ? NR : NW], s->out, s->out + 128 * LANES * sizeof(Out),
                       round, EPOCHS, row.prime, row.lever, row.spin, seed * 7919 + round};
                int fixed; CUDA(cuFuncGetAttribute(&fixed, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, f));
                CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, s->shared - fixed));
                void* args[]{&a}; CUDA(cuLaunchKernel(f, grid, 1, 1, threads, 1, 1, s->shared - fixed, s->stream, args, nullptr)); CUDA(cuEventRecord(s->done, s->stream));
            }
            const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(20);
            for (auto* s : sides) if (s->ran) {
                CUresult rc; while ((rc = cuEventQuery(s->done)) == CUDA_ERROR_NOT_READY)
                    if (std::chrono::steady_clock::now() > deadline) { std::cerr << "WATCHDOG " << row.name << '\n'; if (two) kill(sh->kid[!s->who], SIGKILL); std::_Exit(124); }
                if (rc) std::cerr << row.name << " side " << s->who << '\n';
                CUDA(rc);
            }
            meet();
            for (auto* s : sides) {
                Sum& sum = sh->sum[s->who][i - first];           // a process adds to its own alone
                s->use(); if (s->ran) CUDA(cuMemcpyDtoH(s->host.data(), s->out, s->host.size() * sizeof(Out)));
                if (kind == 'l') { if (s->ran) { auto* f = reinterpret_cast<float*>(s->host.data()); for (int j = 0; j < 3; ++j) sum.lat[j] += f[j] / row.launches; } continue; }
                if (s->ran && kind != 'a' && kind != 'u') for (std::size_t j = 0; j < s->host.size(); ++j) {
                    const Out& o = s->host[j]; const bool reads = j >= 128 * LANES;
                    if (!reads) { sum.missed += o.timeouts; sum.cycles += o.cycles; sum.steps += kind == 't' ? o.checked : o.cycles ? EPOCHS : 0; sum.slowest = std::max(sum.slowest, o.slowest); for (int k = 0; k < 3; ++k) sum.under[k] += o.under[k]; continue; }
                    sum.checked += o.checked; sum.stale += o.stale; sum.odd += o.odd; sum.timeouts += o.timeouts; sum.waited += o.waited; sum.primebad += o.primebad; sum.torn += o.torn;
                }
                if (s->who == row.home[0] && (kind == 'o' || kind == 'u')) {       // what the slots hold in the end
                    static std::vector<u32> v; v.resize(ARENA / 128 * 4); CUDA_MEMCPY2D c{}; c.srcMemoryType = CU_MEMORYTYPE_DEVICE; c.srcDevice = s->at[0][dm]; c.srcPitch = 128;
                    c.dstMemoryType = CU_MEMORYTYPE_HOST; c.dstHost = v.data(); c.dstPitch = 16; c.WidthInBytes = 16; c.Height = std::size_t(grid) * EPOCHS * LANES; CUDA(cuMemcpy2D(&c));
                    for (std::size_t j = 0; j < c.Height * 4; j += 4) { ++sum.slots; sum.lost += v[j] != round || v[j + 3] != round; }
                }
                if (s->who == row.home[0] && kind == 'a') {
                    std::vector<u32> v(64 * 32); CUDA(cuMemcpyDtoH(v.data(), s->at[0][dm], v.size() * 4)); u64 n = 0; for (int j = 0; j < 64; ++j) n += v[j * 32];
                    const u64 all = u64(grid) * threads * EPOCHS * (row.kernel[1] == "-" ? 1 : 2); sum.slots += all; sum.lost += all - n;
                }
            }
            meet();
        }
        const double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
        for (std::size_t i = first; lead && i < last; ++i) {
            const Row& r = rows[i]; Sum s = sh->sum[0][i - first]; const Sum& q = sh->sum[1][i - first];
            for (u64 Sum::*f : {&Sum::checked, &Sum::stale, &Sum::odd, &Sum::timeouts, &Sum::waited, &Sum::primebad, &Sum::torn, &Sum::missed, &Sum::cycles, &Sum::steps, &Sum::lost, &Sum::slots}) s.*f += q.*f;
            std::cout << r.name << ' ' << r.kernel[0] << ' ' << r.kernel[1] << " home=" << "wr"[r.home[0]] << "wr"[r.home[1]] << " maps=" << r.maps[0] << '/' << r.maps[1]
                      << " prime=" << r.prime << " lever=" << r.lever << " spin=" << r.spin << " launches=" << r.launches;
            if (r.kernel[0][0] == 'l') std::cout << " cold=" << s.lat[0] << " again=" << s.lat[1] << " other_sm=" << s.lat[2];
            else if (r.kernel[0][0] == 't') std::cout << " steps=" << s.steps << " cycles=" << double(s.cycles) / s.steps << " slowest=" << s.slowest;
            else std::cout << " checked=" << s.checked << " stale=" << s.stale << " odd=" << s.odd << " timeouts=" << s.timeouts << " waited=" << s.waited
                           << " primebad=" << s.primebad << " torn=" << s.torn << " unmet=" << s.missed;
            if (s.slots) std::cout << " slots=" << s.slots << " lost=" << s.lost;
            if (s.steps && r.kernel[0][0] != 't') std::cout << " step=" << double(s.cycles) / s.steps << " under3k=" << s.under[0] << " under10k=" << s.under[1] << " under30k=" << s.under[2];
            std::cout << std::endl;
        }
        if (lead && last > first) std::cout << "group " << sec << " s\n" << std::endl;
        if (last < rows.size()) ++last;                           // the blank row
    }
}

int main(int argc, char** argv) {
    if (argc != 7) { std::cerr << "harness CUBIN PLAN one|two WRITER_GPU READER_GPU SEED\n"; return 2; }
    std::vector<Row> rows; std::ifstream plan(argv[2]); std::string text;
    while (std::getline(plan, text)) {
        if (!text.empty() && text[0] == '#') continue;
        std::istringstream in(text); Row r; std::string d, f;
        if (in >> r.name && !(in >> r.kernel[0] >> r.kernel[1] >> d >> f >> r.maps[0] >> r.maps[1] >> r.prime >> r.lever >> r.spin >> r.launches)) { std::cerr << "bad plan: " << text << '\n'; return 2; }
        r.home[0] = d == "r"; r.home[1] = f == "r"; rows.push_back(r);
    }
    two = !std::strcmp(argv[3], "two"); const int gpu[2]{std::atoi(argv[4]), std::atoi(argv[5])}; const u32 seed = std::atoi(argv[6]);
    sh = static_cast<Shared*>(mmap(nullptr, sizeof(Shared), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0));
    if (!two) {
        Side w{0}, r{1}; std::vector<Side*> sides{&w, &r}; open(w, gpu[0], argv[1]); open(r, gpu[1], argv[1]); map(sides); drive(sides, rows, seed, gpu[0] == gpu[1]); return 0;
    }
    pthread_barrierattr_t at; pthread_barrierattr_init(&at); pthread_barrierattr_setpshared(&at, PTHREAD_PROCESS_SHARED); pthread_barrier_init(&sh->meet, &at, 2);
    for (auto& c : channel) if (socketpair(AF_UNIX, SOCK_DGRAM, 0, c)) return 1;
    for (int k = 0; k < 2; ++k) if (!(sh->kid[k] = fork())) {      // before any CUDA call
        Side s{k}; std::vector<Side*> sides{&s}; open(s, gpu[k], argv[1]); map(sides); meet(); drive(sides, rows, seed, gpu[0] == gpu[1]); std::exit(0);
    }
    int bad = 0; for (int k = 0; k < 2; ++k) { int st; const pid_t p = wait(&st); if (st) { bad = 1; kill(sh->kid[p == sh->kid[0]], SIGKILL); std::cerr << "child status " << st << '\n'; } }
    return bad;
}
