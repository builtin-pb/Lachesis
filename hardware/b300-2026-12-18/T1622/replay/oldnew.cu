#define main test_main
#include "../../../tests/mma-sync-shapes/test.cu"
#undef main
// the T1622 run's as-compiled predictor: an infinite first-HMMA result decoded as if finite
static uint64_t old_compiled(const Form& f, const Trial& T, int m, int n) {
  const bool d16 = f.c == F16;
  const Rho rho = d16 ? RNE16 : RZ32;
  uint64_t h = 0;
  for (int half = 0; half < 2; ++half) {
    std::vector<Term> terms;
    for (int k = 0; k < f.K; ++k) {
      if (((k & 3) >= 2) != (half == 1)) continue;
      const Num a = dec(f.a, T.A[m * f.K + k]), b = dec(f.b, T.B[k * 8 + n]);
      Term t{a.s ^ b.s, a.M * b.M, a.Q + b.Q, 0};
      if (t.M) t.e = std::max(lead(a), esub(F16)) + std::max(lead(b), esub(F16));
      terms.push_back(t);
    }
    const Num hn = dec(f.c, h);
    terms.push_back({hn.s, hn.M, hn.Q, hn.M ? std::max(lead(hn), esub(f.c)) : 0});
    h = fdpa_once(terms, d16 ? -21 : -133, 25, rho, false, false);
  }
  const uint64_t c = T.C[m * 8 + n];
  if (!d16) { const float r = (float)fval(F32, c) + (float)fval(F32, h); uint32_t u; memcpy(&u, &r, 4); return u; }
  if (!finite(F16, h)) return h;
  const double r = fval(F16, c) + fval(F16, h);
  if (r == 0) return std::signbit(r) ? 0x8000 : 0;
  const Num x = dec(F64, b64(r));
  return round_to(x.s, x.M, x.Q, RNE16, false);
}
int main() {
  g_dry = "mmasim";
  for (const Form& f : FORMS) {
    if (strcmp(f.mode, "f8")) continue;
    run_layout(f);                                    // consumes the same random labels as the run
    const auto camps = float_campaigns(f);
    for (const Campaign& cp : camps) {
      long d = 0, inf1 = 0;
      for (const Trial& t : cp.trials) for (int c = 0; c < f.M * 8; ++c) {
        const FCfg nc = float_alts(f).back();
        uint64_t nw = 0; for (const FCfg& x : float_alts(f)) if (x.compiled) nw = pred_float(f, x, t, c / 8, c % 8);
        if (nw != old_compiled(f, t, c / 8, c % 8)) ++d;
        (void)nc;
      }
      printf("OLDNEW %s %s old_vs_new_differ=%ld\n", f.ptx, cp.name.c_str(), d);
    }
  }
}
