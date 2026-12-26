// fa4sim: a CPU simulation of one row of FA4's one-CTA kernel (kernels/in-scope/fa4-1cta.ptx) as the output proof
// describes it: D15 MMAs (Model/Numerics.lean, blackwell: F = 25, one 16-element chunk per instruction, floor -133,
// RZ into .f32), IEEE fma/add/mul (RN), the FMA-emulated ex2 on columns 44-47, 60-63, 76-79, 92-95 (K:2428ff), the
// hardware ex2.approx / rcp.approx / lg2.approx modelled (correctly rounded, ftz) unless a measured table overrides,
// the lazy rescale (K:3248-3256: keep the old max while c*(m_old - m_new) >= -8), the row sum's eight lane chains
// (K:3934-4065), the correction (O *= factor before the block's PV), and the epilogue (K:4681ff, K:5440ff).
#pragma once
#include <cmath>
#include <cstdint>
#include <cstring>
#include <map>
#include <vector>
#include <stdexcept>

namespace fa4sim {

inline float F(std::uint32_t w) { float f; std::memcpy(&f, &w, 4); return f; }
inline std::uint32_t W(float f) { std::uint32_t w; std::memcpy(&w, &f, 4); return w; }

// ---- D15 ----
struct Term { std::int64_t sig; int exp; int frac; };  // value sig * 2^(exp - frac), sig signed

inline Term f16Term(std::uint16_t h) {
    int e = (h >> 10) & 31, m = h & 1023;
    if (e == 31) throw std::runtime_error("nonfinite f16");
    Term t;
    if (e == 0) { t.sig = m; t.exp = -14; } else { t.sig = m + 1024; t.exp = e - 15; }
    t.frac = 10;
    if (h & 0x8000) t.sig = -t.sig;
    return t;
}
inline Term f32Term(std::uint32_t w) {
    int e = (w >> 23) & 255; std::int64_t m = w & 0x7fffff;
    if (e == 255) throw std::runtime_error("nonfinite f32 C");
    Term t;
    if (e == 0) { t.sig = m; t.exp = -126; } else { t.sig = m + (1 << 23); t.exp = e - 127; }
    t.frac = 23;
    if (w >> 31) t.sig = -t.sig;
    return t;
}
inline Term mul(const Term& a, const Term& b) { return Term{a.sig * b.sig, a.exp + b.exp, a.frac + b.frac}; }

// s * 2^q rounded toward zero into .f32 (+0 for zero; overflow to infinity is not reached by these inputs)
inline std::uint32_t rzF32(__int128 s, int q) {
    if (s == 0) return 0;
    std::uint32_t sign = s < 0 ? 0x80000000u : 0;
    unsigned __int128 a = s < 0 ? (unsigned __int128)(-s) : (unsigned __int128)s;
    int n = 0; { unsigned __int128 t = a; while (t) { ++n; t >>= 1; } }
    int E = q + n - 1;  // value in [2^E, 2^(E+1))
    if (E > 127) return sign | 0x7f800000u;
    if (E >= -126) {
        int sh = n - 24;  // keep 24 bits
        std::uint64_t m = sh >= 0 ? (std::uint64_t)(a >> sh) : (std::uint64_t)(a << (-sh));
        return sign | (std::uint32_t(E + 127) << 23) | (std::uint32_t(m) & 0x7fffff);
    }
    // subnormal: quantum 2^-149
    int sh = -149 - q;  // a * 2^q / 2^-149 = a >> sh
    std::uint64_t m = sh >= 0 ? (sh >= 127 ? 0 : (std::uint64_t)(a >> sh)) : (std::uint64_t)(a << (-sh));
    return m ? (sign | std::uint32_t(m)) : 0;
}

// One instruction's chunk: C's bits and 16 products, fused in the window and rounded RZ into .f32 (Numerics.addChunk).
inline std::uint32_t chunk(std::uint32_t c, const Term* ps, int np) {
    Term ct = f32Term(c);
    int E = -133;
    if (ct.sig) E = std::max(E, ct.exp);
    for (int i = 0; i < np; ++i) if (ps[i].sig) E = std::max(E, ps[i].exp);
    int q = E - 25;
    __int128 s = 0;
    auto add = [&](const Term& t) {
        if (!t.sig) return;
        int sh = t.exp - t.frac - q;
        if (sh >= 0) s += (__int128)t.sig << sh;
        else if (sh < 63) s += t.sig / ((std::int64_t)1 << (-sh));  // C++ division truncates toward zero (Int.tdiv)
    };
    add(ct);
    for (int i = 0; i < np; ++i) add(ps[i]);
    return rzF32(s, q);
}

// ---- IEEE single ops (RN) ----
inline float fmaRN(float a, float b, float c) { return std::fma(a, b, c); }
inline float addRN(float a, float b) { volatile float r = a + b; return r; }
inline float subRN(float a, float b) { volatile float r = a - b; return r; }
inline float mulRN(float a, float b) { volatile float r = a * b; return r; }
// add.rm: round toward minus infinity (x + 1.5*2^23 with x in [-127, 2^22]: exact via double then floor to the grid)
inline float addRM(float a, float b) {
    double s = double(a) + double(b);  // exact: both in single, exponent gap < 53 here
    float r = float(s);                // nearest; fix up to toward -inf
    if (double(r) > s) r = std::nextafter(r, -INFINITY);
    return r;
}

// .f32 -> .f16 round to nearest even, subnormals kept (cvt.rn.f16x2.f32)
inline std::uint16_t f16RN(float x) {
    double v = x;
    std::uint16_t sign = std::signbit(v) ? 0x8000 : 0;
    double a = std::fabs(v);
    if (std::isnan(a)) return 0x7e00;
    if (a == 0) return sign;
    int e2; std::frexp(a, &e2); int E = e2 - 1;
    int q = E < -14 ? -24 : E - 10;
    double r = std::nearbyint(std::ldexp(a, -q));
    std::uint32_t m = std::uint32_t(r);
    if (q == -24) { return std::uint16_t(sign | m); }
    if (m == 2048) { m = 1024; ++E; }
    if (E > 15) return std::uint16_t(sign | 0x7c00);
    return std::uint16_t(sign | ((E + 15) << 10) | (m - 1024));
}
inline double f16Val(std::uint16_t h) {
    int e = (h >> 10) & 31, m = h & 1023;
    double v = e == 0 ? std::ldexp(double(m), -24) : std::ldexp(double(m + 1024), e - 25);
    return (h & 0x8000) ? -v : v;
}

// ---- approximate instructions ----
struct Approx {
    std::map<std::uint32_t, std::uint32_t> ex2, rcp, lg2;  // measured: input bits -> output bits
    std::vector<std::uint32_t>* logEx2 = nullptr, *logRcp = nullptr, *logLg2 = nullptr;  // inputs seen (for the probe)
    long missEx2 = 0, missRcp = 0, missLg2 = 0;
    static float ftz(float x) { return (std::fpclassify(x) == FP_SUBNORMAL) ? std::copysign(0.0f, x) : x; }
    float ex2f(float x) {
        x = ftz(x);
        std::uint32_t k = W(x);
        if (logEx2) logEx2->push_back(k);
        auto it = ex2.find(k);
        if (it != ex2.end()) return F(it->second);
        ++missEx2;
        if (std::isinf(x)) return x < 0 ? 0.0f : x;
        return ftz(float(std::exp2(double(x))));
    }
    float rcpf(float x) {
        x = ftz(x);
        std::uint32_t k = W(x);
        if (logRcp) logRcp->push_back(k);
        auto it = rcp.find(k);
        if (it != rcp.end()) return F(it->second);
        ++missRcp;
        return ftz(float(1.0 / double(x)));
    }
    float lg2f(float x) {
        x = ftz(x);
        std::uint32_t k = W(x);
        if (logLg2) logLg2->push_back(k);
        auto it = lg2.find(k);
        if (it != lg2.end()) return F(it->second);
        ++missLg2;
        return float(std::log2(double(x)));
    }
};

inline bool emulated(int col) { int g = col & 15; return col >= 32 && col < 96 && g >= 12; }  // 44-47, 60-63, 76-79, 92-95

// FA4's software exp2 (K:2428-2470): clip at -127, floor by add.rm with 1.5*2^23, cubic by three FMAs, splice.
inline float ex2Emulated(float x) {
    const float big = F(0x4B400000);
    float xc = std::fmax(x, F(0xC2FE0000));  // max.f32 x, -127 (x = -inf gives -127)
    if (std::isnan(x)) xc = F(0xC2FE0000);
    float r = addRM(xc, big);
    float jf = subRN(r, big);
    float f = subRN(xc, jf);
    float p = fmaRN(F(0x3D9DF09D), f, F(0x3E6906A4));
    p = fmaRN(p, f, F(0x3F31F519));
    p = fmaRN(p, f, F(0x3F800000));
    std::uint32_t out = (W(r) << 23) + W(p);
    return F(out);
}

struct RowOut {
    std::uint16_t o[128];
    float y[128];      // the f32 value before the final conversion, y = RN(o * rcp.approx(l))
    std::uint32_t lse;
    float l, m;        // final sum and saved reference (raw score)
    int rescales;
    std::vector<float> P;  // optional: P per key (only if keepP)
};

// One row: q (128 f16), K and V rows (n x 128 f16, row-major with stride 128), scale c.
// vcols: which O columns to compute (all 128 by default).
inline RowOut simulateRow(const std::uint16_t* q, const std::uint16_t* K, const std::uint16_t* V, unsigned n, float c,
                          Approx& ap, bool keepP = false) {
    RowOut out{};
    const unsigned B = (n + 127) / 128;
    Term qt[128];
    for (int k = 0; k < 128; ++k) qt[k] = f16Term(q[k]);
    float oacc[128];
    for (int e = 0; e < 128; ++e) oacc[e] = 0.0f;
    bool haveO = false;
    float mOld = 0, lOld = 0;
    out.rescales = 0;
    if (keepP) out.P.assign(size_t(B) * 128, 0.0f);
    std::vector<Term> vt(128 * 128);
    for (unsigned z = 0; z < B; ++z) {
        const unsigned blk = B - 1 - z;  // the kernel visits the last block first
        float s[128];
        for (int j = 0; j < 128; ++j) {
            unsigned key = blk * 128 + j;
            if (key >= n) { s[j] = -INFINITY; continue; }
            const std::uint16_t* kr = K + size_t(key) * 128;
            std::uint32_t acc = 0;
            Term ps[16];
            for (int t = 0; t < 8; ++t) {
                for (int i = 0; i < 16; ++i) ps[i] = mul(qt[16 * t + i], f16Term(kr[16 * t + i]));
                acc = chunk(acc, ps, 16);
            }
            s[j] = F(acc);
        }
        float factor = 1.0f, ref;
        if (z == 0) {
            float mx = -INFINITY;
            for (int j = 0; j < 128; ++j) mx = std::fmax(mx, s[j]);
            float m0 = (mx != -INFINITY) ? mx : 0.0f;
            mOld = mx;  // saved max (r3622)
            ref = m0;
        } else {
            float mx = mOld;
            for (int j = 0; j < 128; ++j) mx = std::fmax(mx, s[j]);
            float mc = (mx != -INFINITY) ? mx : 0.0f;
            float d = subRN(mOld, mc);
            float t = mulRN(c, d);
            float fac = ap.ex2f(t);
            if (t >= F(0xC1000000)) { ref = mOld; factor = 1.0f; }
            else { ref = mc; factor = fac; mOld = mx; ++out.rescales; }
        }
        float off = subRN(0.0f, mulRN(c, ref));
        float P[128];
        std::uint16_t p[128];
        for (int j = 0; j < 128; ++j) {
            float x = fmaRN(s[j], c, off);
            P[j] = emulated(j) ? ex2Emulated(x) : ap.ex2f(x);
            p[j] = f16RN(P[j]);
            if (keepP) out.P[size_t(blk) * 128 + j] = P[j];
        }
        // row sum: four chains of packed pairs; chain ch takes pairs ch, ch+4, ..., lanes lo (even col) / hi (odd col)
        float acc[4][2];
        for (int ch = 0; ch < 4; ++ch)
            for (int h = 0; h < 2; ++h) {
                float a;
                int i0;
                if (z > 0 && ch == 0) {  // seed (l*factor, 0) + pair 0
                    float seed = h == 0 ? mulRN(lOld, factor) : 0.0f;
                    a = addRN(seed, P[2 * ch + h]);
                    i0 = 1;
                } else {
                    a = addRN(P[2 * ch + h], P[8 + 2 * ch + h]);
                    i0 = 2;
                }
                for (int i = i0; i < 16; ++i) a = addRN(a, P[8 * i + 2 * ch + h]);
                acc[ch][h] = a;
            }
        float t2[2];
        for (int h = 0; h < 2; ++h) t2[h] = addRN(addRN(acc[0][h], acc[1][h]), addRN(acc[2][h], acc[3][h]));
        lOld = addRN(t2[0], t2[1]);
        // correction then PV
        if (z > 0 && factor != 1.0f)
            for (int e = 0; e < 128; ++e) oacc[e] = mulRN(oacc[e], factor);
        Term pt[128];
        for (int j = 0; j < 128; ++j) pt[j] = f16Term(p[j]);
        for (int j = 0; j < 128; ++j) {
            unsigned key = blk * 128 + j;
            for (int e = 0; e < 128; ++e) vt[j * 128 + e] = f16Term(key < n ? V[size_t(key) * 128 + e] : 0);
        }
        for (int e = 0; e < 128; ++e) {
            std::uint32_t a = haveO ? W(oacc[e]) : 0;
            Term ps[16];
            for (int t = 0; t < 8; ++t) {
                for (int i = 0; i < 16; ++i) ps[i] = mul(pt[16 * t + i], vt[(16 * t + i) * 128 + e]);
                a = chunk(a, ps, 16);
            }
            oacc[e] = F(a);
        }
        haveO = true;
    }
    out.l = lOld;
    out.m = mOld;
    float R = ap.rcpf(lOld != 0.0f ? lOld : 1.0f);
    for (int e = 0; e < 128; ++e) { out.y[e] = mulRN(oacc[e], R); out.o[e] = f16RN(out.y[e]); }
    if (lOld != 0.0f) {
        float g = ap.lg2f(lOld);
        float y = fmaRN(c, mOld, g);
        out.lse = W(mulRN(y, F(0x3F317218)));
    } else out.lse = W(-INFINITY);
    return out;
}

}  // namespace fa4sim
