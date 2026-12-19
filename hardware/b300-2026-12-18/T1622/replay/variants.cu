#define main test_main
#include "../../../tests/mma-sync-shapes/test.cu"
#undef main
// Variants of the compiled fp8 function, counted against it on the T1622 run's inputs (same seed and order).
struct Var { const char* name; int split, F; bool rnmid, cfirst, rzadd, rawsub; };
static bool inhalf(int split, int k, int half) {
  const bool second = split == 0 ? (k & 3) >= 2 : split == 1 ? k >= 16 : (k & 1);
  return second == (half == 1);
}
static uint64_t var_pred(const Form& f, const Var& v, const Trial& T, int m, int n) {
  const bool d16 = f.c == F16;
  const Rho rho = d16 ? RNE16 : RZ32;
  const uint64_t c = T.C[m * 8 + n];
  uint64_t h = v.cfirst ? c : 0;
  for (int half = 0; half < 2; ++half) {
    if (!finite(f.c, h)) break;
    std::vector<Term> terms;
    for (int k = 0; k < f.K; ++k) {
      if (!inhalf(v.split, k, half)) continue;
      const Num a = dec(f.a, T.A[m * f.K + k]), b = dec(f.b, T.B[k * 8 + n]);
      Term t{a.s ^ b.s, a.M * b.M, a.Q + b.Q, 0};
      if (t.M) t.e = v.rawsub ? std::max(lead(a), esub(f.a)) + std::max(lead(b), esub(f.b))
                              : std::max(lead(a), esub(F16)) + std::max(lead(b), esub(F16));
      terms.push_back(t);
    }
    const Num hn = dec(f.c, h);
    terms.push_back({hn.s, hn.M, hn.Q, hn.M ? std::max(lead(hn), esub(f.c)) : 0});
    if (v.rnmid && !d16) {                                     // nearest-even f32 intermediate: exact sum at F, then RN via double
      h = fdpa_once(terms, -133, v.F, RZ32, false, false);
      // recompute with RN: sum exactly (F 110) then round to f32 nearest
      int emax = INT_MIN; for (auto& t : terms) emax = std::max(emax, t.M ? t.e : -133);
      long double s = 0; for (auto& t : terms) if (t.M) { const int sh = t.Q + v.F - emax; long double u = sh >= 0 ? ldexpl((long double)t.M, sh) : truncl(ldexpl((long double)t.M, sh)); s += t.s ? -u : u; }
      const float r = (float)ldexpl(s, emax - v.F); uint32_t u; memcpy(&u, &r, 4); h = (r == 0) ? 0 : u;
    } else h = fdpa_once(terms, d16 ? -21 : -133, v.F, rho, false, false);
  }
  if (v.cfirst) return h;
  if (!d16) {
    if (v.rzadd) { Num x = dec(F32, c), y = dec(F32, h); std::vector<Term> t2 = {{x.s, x.M, x.Q, x.M ? std::max(lead(x), -126) : 0}, {y.s, y.M, y.Q, y.M ? std::max(lead(y), -126) : 0}};
                   return fdpa_once(t2, -133, 110, RZ32, false, false); }
    const float r = (float)fval(F32, c) + (float)fval(F32, h); uint32_t u; memcpy(&u, &r, 4); return u;
  }
  if (!finite(F16, h)) return h;
  const double r = fval(F16, c) + fval(F16, h);
  if (r == 0) return std::signbit(r) ? 0x8000 : 0;
  const Num x = dec(F64, b64(r));
  return round_to(x.s, x.M, x.Q, RNE16, false);
}
int main() {
  g_dry = "mmasim";
  const Var V[] = {{"compiled", 0, 25, 0, 0, 0, 0}, {"contiguous-halves-k0-15", 1, 25, 0, 0, 0, 0}, {"even-odd-k-halves", 2, 25, 0, 0, 0, 0},
                   {"F24-in-HMMA", 0, 24, 0, 0, 0, 0}, {"F26-in-HMMA", 0, 26, 0, 0, 0, 0}, {"RN-f32-intermediate", 0, 25, 1, 0, 0, 0},
                   {"C-as-first-HMMA-accumulator", 0, 25, 0, 1, 0, 0}, {"C-added-RZ", 0, 25, 0, 0, 1, 0},
                   {"fp8-raw-subnormal-exponent", 0, 25, 0, 0, 0, 1}};
  for (const Form& f : FORMS) {
    if (strcmp(f.mode, "f8")) continue;
    run_layout(f);
    const auto camps = float_campaigns(f);
    for (const Var& v : V) {
      if (f.c == F16 && (v.rnmid || v.rzadd)) continue;
      long d = 0, dfull = 0;
      for (const Campaign& cp : camps) for (const Trial& t : cp.trials) for (int c = 0; c < f.M * 8; ++c) {
        const bool x = var_pred(f, v, t, c / 8, c % 8) != var_pred(f, V[0], t, c / 8, c % 8);
        if (cp.name == "rand-full-range") dfull += x; else d += x;
      }
      printf("VARIANT %s %s differ_from_compiled=%ld%s\n", f.ptx, v.name, d, f.c == F16 ? (" (rand-full-range excluded; there " + std::to_string(dfull) + ")").c_str() : "");
    }
  }
}
