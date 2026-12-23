import Proofs.Small.RingKernel.Exec

/-!
# The mbarrier ring: the program does not hang

`not_hangs`: for every launch of a one-dimensional block of one CTA of 2 to 1024 threads, every pointer and every `n`,
`RingKernel`'s kernel does not hang (`Prog.Hangs`): no execution of runs stopped anywhere, admitted or not, stalls
(`Exec.HangAt`) where each thread whose events are all done has exited. With `ends` (a bound on every run's length)
every fair run ends (D-FAIR). A reader stuck at its store (a pointer outside an allocation) has its events done and has
not exited, so it is in no stall; `defined` rules it out for the launches it covers.

**The rank** (`rk`): a thread's wait at its warp's barrier word 0, at the barrier's word 1; round `m`'s waits on the
ring, thread 0's on `empty[m % 2]` `2 + 2m`, a reader's on `full[m % 2]` `3 + 2m` (`block_cases`: nothing else blocks).
In a stall take a waiting event of least rank (`Exec.no_hang_least`): every arrival its word needs is done, since an
arrival not done lies after a waiting event of its thread, of lower rank; and it is in the runs, since each thread
exited, its records whole, or waits at no lower rank, at the round of that arrival or later (`prefix_le`: an annotated
thread's records are a prefix of its records to its exit, its rounds no more than the argument its parameter load read).
The stall's execution of the events done executes the runs as far as they go (`Prog.Executes.performs`), so `ring` gives
each slot a `Ring` there and `bar_word` the barrier's word (`Exec.BarWord`); each warp's word is counted (`word_counted`). A
warp's wait then answers on its word's last count (`Exec.Counted.answer`), the barrier's wait on its word's last state, past phase 0
(`BarWord.phase`, `BarWord.last`); a ring's wait answers on its word's last state, which has counted exactly the
arrivals of the uses before it (`Ring.no_hang_full`, `Ring.no_hang_empty`, `MbWord.last`): a later use's arrival would
need this wait's thread's next arrival. The rounds each thread makes are the argument `n` read by its parameter load,
done before the barrier, in the stall's execution (`param_n`).
-/

namespace Lachesis.RingKernel

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- **A waiting event's rank**: a thread's wait at its warp's barrier word 0 (stage 1 of its barrier record), at the
barrier's word 1 (stage 3); round `m`'s waits on the ring, thread 0's on `empty` (record `26 + 18·m`) `2 + 2m`, a
reader's on `full` (record `21 + 18·m`) `3 + 2m`. -/
def rk {B p n : Nat} {allocs : List Alloc} {E : Type} (X : Exec (ids (Th B p n allocs) Nat Nat Loc) E) (e : E) : Nat :=
  match X.ev e with
  | .own t r k _ =>
    if r.2 = pl t.2 then k / 2 else if (t.2 : Nat) = 0 then 2 + 2 * ((r.2 - 24) / 18) else 3 + 2 * ((r.2 - 19) / 18)
  | _ => 0

section Block

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc}
  (hB2 : 2 ≤ B) (hB : B ≤ 1024) {runs : Th B p n allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch B p n allocs).prog d).env th) (((launch B p n allocs).prog d).env th).start
    (runs th) s)
  {E : Type} {X : Exec (ids (Th B p n allocs) Nat Nat Loc) E} (hx : ((launch B p n allocs).prog d).ExecutesUpTo runs X)
include hd hB2 hB hrun hx

/-- **What blocks, and its rank**: a thread's waits at its barrier record, at its warp's word and the barrier's; thread
0's wait of round `m` on `empty[m % 2]`; a reader's on `full[m % 2]`. -/
theorem block_cases {b : E} (hb : X.blocks b) : ∃ (t : Th B p n allocs) (i k : Nat) (x : Ev Loc),
    X.ev b = .own t (t, i) k x ∧
    ((i = pl t.2 ∧ ((k = 1 ∧ rk X b = 0 ∧ ∃ w0, x = .acc ⟨[wl ((launch B p n allocs).env d t.1 t.2)], .read .weak (.wait (.reached (((launch B p n allocs).env d t.1 t.2).peers))) w0⟩) ∨
      (k = 3 ∧ rk X b = 1 ∧ ∃ q w, x = .acc ⟨[R], .read (.strong .acquire .cta) (.wait (.past q)) w⟩))) ∨
    ((t.2 : Nat) = 0 ∧ k = 1 ∧ ∃ m, i = 24 + 18 * m ∧ rk X b = 2 + 2 * m ∧ ∃ v,
      x = .acc ⟨(mb "empty" (m % 2)), .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 0))) v⟩) ∨
    ((t.2 : Nat) ≠ 0 ∧ k = 1 ∧ ∃ m, i = 19 + 18 * m ∧ rk X b = 3 + 2 * m ∧ ∃ v,
      x = .acc ⟨(mb "full" (m % 2)), .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 1))) v⟩)) := by
  rcases (ev_shape hd hB2 hB hrun).ev_cases hx (th_units hd hB2 hB hrun) b with ⟨l, h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · simp [Exec.blocks, h, Exec.acc?] at hb
  obtain ⟨hR, hS⟩ := env_R (d := d) t
  have hrk : rk X b = if i = pl t.2 then k / 2 else if (t.2 : Nat) = 0 then 2 + 2 * ((i - 24) / 18)
      else 3 + 2 * ((i - 19) / 18) := by simp [rk, h]
  refine ⟨t, i, k, x, h, ?_⟩
  simp only [Shape] at hsh
  rcases hsh with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, w, -, ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩⟩ |
    ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨rfl, rfl, -, w0, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨rfl, rfl, -, q, w, rfl⟩ |
    ⟨ht, -, m, ⟨-, -, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, v, rfl⟩⟩ |
    ⟨ht, -, m, ⟨-, -, v, rfl⟩ | ⟨rfl, rfl, v, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, -, v, rfl⟩⟩ | ⟨-, -, -, -, ls, nn, rfl, -⟩ |
    rfl
  all_goals try (simp [Exec.blocks, h, Op.blocks, Exec.acc?] at hb; done)
  · exact .inl ⟨rfl, .inl ⟨rfl, by simp [hrk], w0, rfl⟩⟩
  · refine .inl ⟨rfl, .inr ⟨rfl, by simp [hrk], q, w, ?_⟩⟩
    rw [hR]
  · refine .inr (.inl ⟨ht, rfl, m, rfl, ?_, v, rfl⟩)
    rw [hrk, ite_eq_right (by unfold pl; split <;> omega), ite_eq_left ht]
    omega
  · refine .inr (.inr ⟨ht, rfl, m, rfl, ?_, v, rfl⟩)
    rw [hrk, ite_eq_right (by unfold pl; split <;> omega), ite_eq_right ht]
    omega

end Block

section Hang

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc}
  (hB2 : 2 ≤ B) (hB : B ≤ 1024)
include hd hB2 hB

/-- **The program does not hang** (`Prog.Hangs`): no execution of runs stopped anywhere, admitted or not, stalls
(`Exec.HangAt`) where each thread whose events are all done has exited. The waiting event `b` of least rank (`rk`,
`Exec.no_hang_least`) answers. Every arrival of its word it needs is in the runs, each thread having exited, its
records whole, or waiting at no lower rank, past that arrival (`prefix_le`), and done, an arrival not done lying after a
waiting event of its thread, of lower rank. In the stall's execution of the events done (`Prog.Executes.performs`) a
warp's wait answers on its word's last count (`Exec.Counted.answer`), the barrier's on its word's last state, past phase 0
(`BarWord.last`), a ring's wait on its word's last state, which counted the arrivals of the uses before it and no more
(`Ring.no_hang_full`, `Ring.no_hang_empty`, `MbWord.last`). -/
theorem not_hangs : ¬((launch B p n allocs).prog d).Hangs := by
  classical
  rintro ⟨runs, -, E, X, D, _, hx, hh, hth⟩
  replace hh := hh.whole
  have hrun : ∀ th, ∃ s, Run (((launch B p n allocs).prog d).env th) (((launch B p n allocs).prog d).env th).start
      (runs th) s := fun th => by obtain ⟨s, g, -⟩ := hth th; exact ⟨s, g⟩
  have hx' := hx
  obtain ⟨name, -, hcov, hn, hro, -⟩ := hx'
  have hDi := hh.1
  have hDw := hx.before hh
  have hDt := hh.held
  refine Exec.no_hang_least (rk X) (fun H hperf hHadm b hb hmin => ?_) hh
  have hH : ((launch B p n allocs).prog d).ExecutesUpTo runs H := hx.performs hDw hperf
  have hXev : ∀ (y : {e // D e}) t r k z, H.ev y = .own t r k z → X.ev y.1 = .own t r k z := fun y t r k z h => by
    have := hperf.1 y; rw [h] at this; exact this.symm
  -- an event is done unless a waiting event of its thread at or before it ranks no lower than `b`
  have hdone : ∀ a (t : Th B p n allocs) i k x, X.ev a = .own t (t, i) k x →
      (∀ b' i' k' y, X.blocks b' → X.ev b' = .own t (t, i') k' y → (i' < i ∨ (i' = i ∧ k' ≤ k)) →
        rk X b' < rk X b) → D a := by
    intro a t i k x ha hlow
    by_contra hna
    obtain ⟨b', hb', hb'a⟩ := hDt a ⟨_, _, _, _, ha⟩ hna
    obtain ⟨t', i', k', y, hb'e, -⟩ := block_cases hd hB2 hB hrun hx.upTo hb'.2.1
    have hpos : t' = t ∧ (i' < i ∨ (i' = i ∧ k' ≤ k)) := by
      rcases hb'a with rfl | ⟨t1, r1, r2, k1, k2, x1, y1, h1, h2, ho⟩
      · rw [ha] at hb'e
        obtain ⟨rfl, h2, rfl, -⟩ := Event.own.inj hb'e
        obtain ⟨-, rfl⟩ := Prod.mk.inj h2
        exact ⟨rfl, .inr ⟨rfl, le_refl _⟩⟩
      · rw [hb'e] at h1; rw [ha] at h2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.own.inj h1
        obtain ⟨h2a, rfl, rfl, rfl⟩ := Event.own.inj h2
        subst h2a
        rw [hro] at ho
        rcases ho with ⟨-, ho⟩ | ⟨ho, hk⟩
        · exact ⟨rfl, .inl ho⟩
        · obtain ⟨-, rfl⟩ := Prod.mk.inj ho; exact ⟨rfl, .inr ⟨rfl, hk.le⟩⟩
    obtain ⟨rfl, hpos⟩ := hpos
    exact absurd (hmin b' hb') (Nat.not_le.2 (hlow b' i' k' y hb'.2.1 hb'e hpos))
  -- nothing blocks before a thread's barrier record, nor at its stage 0
  have hpre : ∀ a (t : Th B p n allocs) i k x, X.ev a = .own t (t, i) k x → (i < pl t.2 ∨ (i = pl t.2 ∧ k = 0)) →
      D a := fun a t i k x ha hi => hdone a t i k x ha fun b' i' k' y hb' hb'e hpos => by
    exfalso
    obtain ⟨t', i'', k'', y', h', hcs⟩ := block_cases hd hB2 hB hrun hx.upTo hb'
    rw [hb'e] at h'
    obtain ⟨rfl, h2, rfl, rfl⟩ := Event.own.inj h'
    obtain ⟨-, rfl⟩ := Prod.mk.inj h2
    rcases hcs with ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ | ⟨ht, rfl, m, rfl, -⟩ | ⟨ht, rfl, m, rfl, -⟩
    · omega
    · omega
    · simp [pl, ht] at hi; omega
    · simp [pl, ht] at hi; omega
  -- each thread exited at its last line, or waits at a blocking event past its barrier's meeting, of rank no lower
  -- than `b`'s
  have hstop : ∀ t : Th B p n allocs, ∃ s, A t.2 B ((launch B p n allocs).env d t.1 t.2) s (runs t) ∧ (s.pc = 57 ∨
      ∃ b' i' k' y, X.WaitsAt D b' ∧ X.ev b' = .own t (t, i') k' y ∧ rk X b ≤ rk X b' ∧
        ((i' = pl t.2 ∧ 0 < k') ∨ pl t.2 < i')) := by
    intro t
    obtain ⟨s, g, hex⟩ := hth t
    have hA := ((th_annot hd hB2 hB t).run g).1
    refine ⟨s, hA, ?_⟩
    by_cases hall : ∀ e, X.thOf e = some t → D e
    · left
      have hlen : (((launch B p n allocs).prog d).env t).code.length = 57 := by
        show ((launch B p n allocs).env d t.1 t.2).code.length = 57
        rw [(KLaunch.kenv (launch B p n allocs) d t.1 t.2).code_is (KDecoded.is_of decoded hd)]; simp [body_length]
      have := List.getElem?_eq_none_iff.1
        (hx.exited ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun (hex hall))
      have := hA.1
      omega
    · right
      push Not at hall
      obtain ⟨e, he, hne⟩ := hall
      have hte : X.IsThread e := by
        rcases (ev_shape hd hB2 hB hrun).ev_cases hx.upTo (th_units hd hB2 hB hrun) e with ⟨l, h⟩ | ⟨t1, i1, k1, j1, x1, h, -⟩
        · simp [Exec.thOf, h] at he
        · exact ⟨_, _, _, _, h⟩
      obtain ⟨b', hb', hb'e⟩ := hDt e hte hne
      have hb't : X.thOf b' = some t := by
        rcases hb'e with rfl | ⟨t1, r1, r2, k1, k2, x1, y1, h1, h2, -⟩
        · exact he
        · simp only [Exec.thOf, h2] at he; simp [Exec.thOf, h1, he]
      obtain ⟨t', i', k', y, hbe', hcs⟩ := block_cases hd hB2 hB hrun hx.upTo hb'.2.1
      obtain rfl : t' = t := by simpa [Exec.thOf, hbe'] using hb't
      refine ⟨b', i', k', y, hb', hbe', hmin b' hb', ?_⟩
      rcases hcs with ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ | ⟨ht, rfl, m, rfl, -⟩ | ⟨ht, rfl, m, rfl, -⟩
      · exact .inl ⟨rfl, by omega⟩
      · exact .inl ⟨rfl, by omega⟩
      · right; simp only [pl, ht, ↓reduceIte]; omega
      · right; simp only [pl, ht, ↓reduceIte]; omega
  -- each thread's records: a prefix of its records to its exit, past its barrier's record, all of them once exited, its
  -- rounds no more than the argument `n` (its parameter load, done, in `H`)
  have hsum : ∀ t : Th B p n allocs, ∃ v0 v1 c i u0 w0 u w xs ys ls, mbCount (B - 1) = some c ∧
      (if (t.2 : Nat) = 0 then xs.length else ys.length) ≤ n % 2 ^ 32 ∧
      runs t <+: recs t.2 v0 v1 c ((launch B p n allocs).env d t.1 t.2) i u0 w0 u w xs ys ls ∧
      pl t.2 < (runs t).length ∧
      (((if (t.2 : Nat) = 0 then xs.length else ys.length) = n % 2 ^ 32 ∧
        runs t = recs t.2 v0 v1 c ((launch B p n allocs).env d t.1 t.2) i u0 w0 u w xs ys ls) ∨
       ∃ b' i' k' y, X.WaitsAt D b' ∧ X.ev b' = .own t (t, i') k' y ∧ rk X b ≤ rk X b') := by
    intro t
    obtain ⟨s, hA, hor⟩ := hstop t
    obtain ⟨v0, v1, -, N, c, -, hN, hc, ⟨hpc, i, hbad⟩ | ⟨i, u0, w0, u, w, xs, ys, ls, -, hxs, hpre', hfull⟩⟩ :=
      prefix_le hA
    · -- a failed meeting: neither exited nor waiting
      exfalso
      rcases hor with h59 | ⟨b', i', k', y, -, hbe', -, hpos⟩
      · omega
      · obtain ⟨n', j, h', -, ho⟩ := Prog.own_name hn hbe'
        obtain ⟨-, rfl⟩ := Prod.mk.inj h'
        have hlt := hx.upTo.own_lt hbe'
        have hpl : (pre t.2 v0 v1 c).length = pl t.2 := by unfold pre pl; split <;> simp
        rw [hbad, List.length_append, hpl, List.length_singleton] at hlt
        obtain ⟨rfl, hk⟩ : i' = pl t.2 ∧ 0 < k' := by omega
        obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
        simp only [ownAt] at ho
        rw [hbad, List.getElem?_append_right (le_of_eq hpl), hpl, Nat.sub_self] at ho
        simp [bad] at ho
    · have hlen : pl t.2 < (runs t).length := by
        rcases hor with h59 | ⟨b', i', k', y, -, hbe', -, hpos⟩
        · rw [(hfull h59).2]; simp only [recs, List.length_append, base_length]; omega
        · have := hx.upTo.own_lt hbe'; omega
      have h3 : (runs t)[1]? = some (ldP p1 v1) := by
        rw [prefix_get hpre' (by unfold pl at hlen; split at hlen <;> omega)]
        unfold recs base pre; simp
      obtain ⟨r1, hr1⟩ := ev_of_rec hd hB2 hB hrun hx h3
      have hD1 := hpre r1 t 1 0 _ hr1 (.inl (by unfold pl; split <;> omega))
      have hN' := param_n hd hB2 hB hrun hH hHadm (r := ⟨r1, hD1⟩) (hperf.own hr1) hN
      subst hN'
      simp only [Nat.mod_mod] at hxs hfull
      refine ⟨v0, v1, c, i, u0, w0, u, w, xs, ys, ls, hc, hxs, hpre', hlen, ?_⟩
      rcases hor with h59 | ⟨b', i', k', y, hb', hbe', hrk', -⟩
      · exact .inl (hfull h59)
      · exact .inr ⟨b', i', k', y, hb', hbe', hrk'⟩
  obtain ⟨t0, ht0⟩ : ∃ t0 : Th B p n allocs, (t0.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]; omega⟩), rfl⟩
  let dflt : Rd B p n allocs :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨1, by simp [KLaunch.nthreads, KLaunch.line]; omega⟩), by simp⟩
  -- each slot's `Ring` in the stall's execution, from thread 0's `init`s, done
  have hringH : ∀ w < 2, ∃ (iF iE : {e // D e}) (cE : MbCount) (AF AE : Finset {e // D e}),
      H.ev iF = .own t0 (t0, 7 + w) 0 (.acc ⟨(mb "full" w), .fresh c1⟩) ∧
      H.ev iE = .own t0 (t0, 9 + w) 0 (.acc ⟨(mb "empty" w), .fresh cE⟩) ∧
      (∀ a, a ∈ AF ↔ ArrF H w a) ∧ (∀ a, a ∈ AE ↔ ArrE H w a) ∧
      Ring H AF AE iF iE c1 cE (fun _ => ()) (reader H dflt) (useOf H) (waitE H w) (waitF H w) := by
    intro w hw
    obtain ⟨s, hA, -⟩ := hstop t0
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -⟩ := hsum t0
    rw [ht0] at hA hlen
    obtain ⟨hF, c, -, hE⟩ := init_rec hA hw (by simpa [pl] using hlen)
    obtain ⟨iF, hiF⟩ := ev_of_rec hd hB2 hB hrun hx hF
    obtain ⟨iE, hiE⟩ := ev_of_rec hd hB2 hB hrun hx hE
    have hDF := hpre iF t0 _ _ _ hiF (.inl (by simp [pl, ht0]; omega))
    have hDE := hpre iE t0 _ _ _ hiE (.inl (by simp [pl, ht0]; omega))
    obtain ⟨AF, AE, hAF, hAE, hR⟩ := ring hd hB2 hB hrun hH hHadm hw (iF := ⟨iF, hDF⟩) (iE := ⟨iE, hDE⟩)
      (hperf.own hiF) (hperf.own hiE) dflt
    exact ⟨⟨iF, hDF⟩, ⟨iE, hDE⟩, c, AF, AE, hperf.own hiF, hperf.own hiE, hAF, hAE, hR⟩
  -- every location's initial value, done
  have hinitH : ∀ l, ∃ x1 : {e // D e}, H.IsInit x1 ∧ H.In x1 l := fun l => by
    obtain ⟨e1, he1⟩ := hcov (.init l) (by simp [Prog.evAt])
    have hi1 : X.ev e1 = .init l ((launch B p n allocs).init d l) := by
      have := hn e1; rw [he1] at this; simp only [Prog.evAt, Option.some.injEq] at this
      cases h : X.ev e1 <;> rw [h] at this <;> simp [Event.mapE] at this
      obtain ⟨rfl, rfl⟩ := this; rfl
    have hH1 := hperf.init (x := ⟨e1, hDi e1 ⟨_, _, hi1⟩⟩) hi1
    exact ⟨_, ⟨_, _, hH1⟩, by simp [Exec.In, Exec.fp, hH1]⟩
  -- each thread's barrier record
  have hbar : ∀ t' : Th B p n allocs, ∃ ins u0 w0 u w, (runs t')[pl t'.2]? =
      some (bar ((launch B p n allocs).env d t'.1 t'.2) ins u0 w0 u w) := by
    intro t'
    obtain ⟨v0, v1, c, i, u0, w0, u, w, xs, ys, ls, -, -, hpre', hlen, -⟩ := hsum t'
    refine ⟨i, u0, w0, u, w, ?_⟩
    rw [prefix_get hpre' hlen]
    by_cases ht : (t'.2 : Nat) = 0
    · simp [recs, base, pre, pl, ht]
    · simp [recs, base, pre, pl, ht]
  -- the waiting event of least rank
  obtain ⟨t, i, k, x, hbe, hcs⟩ := block_cases hd hB2 hB hrun hx.upTo hb.2.1
  have hlt := hx.upTo.own_lt hbe
  rcases hcs with ⟨rfl, ⟨rfl, hrk, w0, rfl⟩ | ⟨rfl, hrk, q, w0, rfl⟩⟩ | ⟨ht, rfl, m, rfl, hrk, vb, rfl⟩ |
    ⟨ht, rfl, m, rfl, hrk, vb, rfl⟩
  · -- a wait at its warp's word: every lane's arrival there is done, as many as the wait counts
    obtain ⟨x1, hx1i, hx1l⟩ := hinitH (wl ((launch B p n allocs).env d t.1 t.2))
    obtain ⟨A, hA, -⟩ := arrivals (fun t' a => ∃ r k s u,
      X.ev a = .own t' r k (.acc ⟨[wl ((launch B p n allocs).env d t.1 t.2)], .rmw s .rendezvousArrive none u⟩))
      fun _ _ _ ⟨_, _, _, _, h⟩ ⟨_, _, _, _, h'⟩ => by
        obtain ⟨rfl, rfl⟩ := arrival_at hd hB2 hB hrun hx.upTo h
        obtain ⟨rfl, rfl⟩ := arrival_at hd hB2 hB hrun hx.upTo h'
        exact (ev_shape hd hB2 hB hrun).acc_unique hx.upTo h h'
    let P : Finset (Th B p n allocs) := Finset.univ.filter fun t' => (t'.2 : Nat) / 32 = (t.2 : Nat) / 32
    have hP : P.card ≤ A.card := by
      have : Nonempty E := ⟨b⟩
      have hex : ∀ t' ∈ P, ∃ a, ∃ r k s u,
          X.ev a = .own t' r k (.acc ⟨[wl ((launch B p n allocs).env d t.1 t.2)], .rmw s .rendezvousArrive none u⟩) := by
        intro t' ht'
        have hw' : (t'.2 : Nat) / 32 = (t.2 : Nat) / 32 := (Finset.mem_filter.1 ht').2
        obtain ⟨ins, u0, w0', u, w, hr⟩ := hbar t'
        have hwl : wl ((launch B p n allocs).env d t'.1 t'.2) = wl ((launch B p n allocs).env d t.1 t.2) := by
          rw [env_wl, env_wl, hw', show t'.1 = t.1 from Fin.ext ((th_cta t').trans (th_cta t).symm)]
        obtain ⟨a, ha⟩ := hx.own_event (t := t') (i := pl t'.2) (k := 0) (j := 1)
          (x := .acc ⟨[wl ((launch B p n allocs).env d t.1 t.2)], .rmw .weak .rendezvousArrive none u0⟩)
          (by simp [ownAt, hr, bar, hwl])
        exact ⟨a, _, _, _, _, ha⟩
      choose! g hg using hex
      refine Finset.card_le_card_of_injOn g (by intro t' ht'; exact (hA _).2 ⟨t', hg t' ht'⟩) ?_
      intro t1 h1 t2 h2 heq
      obtain ⟨r1, k1, s1, u1, e1⟩ := hg t1 h1
      obtain ⟨r2, k2, s2, u2, e2⟩ := hg t2 h2
      rw [heq] at e1; rw [e1] at e2; exact (Event.own.inj e2).1
    have hpeers : ((launch B p n allocs).env d t.1 t.2).peers ≤ A.card := by
      rw [KLaunch.line_peers]
      refine le_trans ?_ hP
      have hlt : ∀ q : Fin (min 32 (B - t.2 / 32 * 32)), t.2 / 32 * 32 + q.val < (launch B p n allocs).nthreads :=
        fun q => by have := q.isLt; simp only [KLaunch.nthreads, PTX.vol, KLaunch.line]; omega
      calc min 32 (B - t.2 / 32 * 32) = (Finset.univ : Finset (Fin (min 32 (B - t.2 / 32 * 32)))).card :=
            (Finset.card_fin _).symm
        _ ≤ P.card := by
          refine Finset.card_le_card_of_injOn (fun q => (t.1, ⟨t.2 / 32 * 32 + q.val, hlt q⟩)) (fun q _ => ?_) ?_
          · simp only [P, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
            have := q.isLt; omega
          · intro q1 _ q2 _ h
            have := congrArg (fun x : Th B p n allocs => (x.2 : Nat)) h
            simp only at this
            exact Fin.ext (by omega)
    refine (word_counted hd hB2 hB hrun hx.upTo t).answer hperf hHadm ((hperf.IsInit x1).1 hx1i) ((hperf.In x1 _).1 hx1l)
      x1.2 (fun a => hA a) (fun a ha => ?_) hbe hpeers
    obtain ⟨t', r, k, s, u, hae⟩ := (hA a).1 ha
    obtain ⟨rfl, rfl⟩ := arrival_at hd hB2 hB hrun hx.upTo hae
    exact hpre a t' _ _ _ hae (.inr ⟨rfl, rfl⟩)
  · -- a wait at the barrier's word: every thread's arrival there is done, so the word's last write is past the
    -- phase the wait's thread joined, 0 (`Exec.BarWord.phase`, `Exec.BarWord.last`)
    have hW := bar_word hd hB2 hB hrun hH
    -- each thread's arrival, done: nothing of its thread before it waits but at its warp's word, of rank 0
    have harr : ∀ t' : Th B p n allocs, ∃ (a : {e // D e}) (u : Val),
        (∃ ins u0 w0 w, (runs t')[pl t'.2]? = some (bar ((launch B p n allocs).env d t'.1 t'.2) ins u0 w0 u w)) ∧
        H.ev a = .own t' (t', pl t'.2) 2 (.acc ⟨[R], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((launch B p n allocs).env d t'.1 t'.2))) none u⟩) := by
      intro t'
      obtain ⟨ins, u0, w0', u, w, hr⟩ := hbar t'
      obtain ⟨hR', hS'⟩ := env_R (d := d) t'
      obtain ⟨a, ha⟩ := hx.own_event (t := t') (i := pl t'.2) (k := 2) (j := 0)
        (x := .acc ⟨[R], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((launch B p n allocs).env d t'.1 t'.2))) none u⟩)
        (by simp [ownAt, hr, bar, hR', hS'])
      have hD := hdone a t' _ _ _ ha fun b' i'' k'' y hb' hb'e hpos => by
        obtain ⟨t'', i3, k3, y3, h', hcs'⟩ := block_cases hd hB2 hB hrun hx.upTo hb'
        rw [hb'e] at h'
        obtain ⟨rfl, h2, rfl, rfl⟩ := Event.own.inj h'
        obtain ⟨-, rfl⟩ := Prod.mk.inj h2
        rw [hrk]
        rcases hcs' with ⟨hi3, ⟨-, h0, -⟩ | ⟨rfl, -⟩⟩ | ⟨ht', rfl, m, rfl, -⟩ | ⟨ht', rfl, m, rfl, -⟩
        · omega
        · omega
        · simp [pl, ht'] at hpos; omega
        · simp [pl, ht'] at hpos; omega
      exact ⟨⟨a, hD⟩, u, ⟨ins, u0, w0', w, hr⟩, hperf.own ha⟩
    -- the wait is for the phase its thread's arrival joined, 0
    obtain ⟨at0, u, ⟨ins, u0, w0', w', hr⟩, hat⟩ := harr t
    have hq : q = u.phase := by
      obtain ⟨hR', -⟩ := env_R (d := d) t
      obtain ⟨n', j', h', -, ho⟩ := Prog.own_name hn hbe
      obtain ⟨-, rfl⟩ := Prod.mk.inj h'
      simp [ownAt, hr, bar, hR'] at ho
      rcases j' with _ | j'
      · simp at ho; exact ho.1.symm
      · simp at ho
    have hph : (H.rv at0).phase = 0 := hW.phase hHadm ⟨_, _, _, hat⟩
    rw [show H.rv at0 = u by simp [Exec.rv, hat, Op.rv?, Exec.acc?]] at hph
    obtain rfl : q = 0 := hq.trans hph
    -- the word's last write in the stall's execution
    obtain ⟨x1, hx1i, hx1l⟩ := hinitH R
    obtain ⟨AH, hAH⟩ := hW.finset
    obtain ⟨wl0, hwl1, hwl2, hwl3⟩ := Exec.last_write (G := H) (A := AH) (l := R) hHadm
      (fun x hx hl => (hW.writes hx hl).imp_right fun ⟨t, ht⟩ => (hAH x).2 ⟨t, ht⟩)
      (fun x hx => let ⟨_, ht⟩ := (hAH x).1 hx; ⟨(BarWord.arr_ev ht).2.1, (BarWord.arr_ev ht).2.2.1⟩) hx1i hx1l
    have hp := hW.last hHadm (p := 0) (fun t' _ => by obtain ⟨a', u', -, ha'⟩ := harr t'; exact ⟨a', ⟨_, _, _, ha'⟩, rfl⟩)
      (t0 := t) (cta_zero hd hB2 hB hrun hH t) hwl1 hwl2 hwl3
    obtain ⟨sl, hsl, -⟩ := hW.wv_bar hHadm hwl1 hwl2
    refine ⟨H.wv wl0, by simp [hsl, Val.obj], ⟨wl0, R, by simp [Exec.In, Exec.fp, hbe, Ev.fp], hwl1, hwl2, hwl3⟩,
      fun w2 l hbl hw2 hwl2' hlast => ?_, ?_⟩
    · obtain rfl : l = R := by simpa [Exec.In, Exec.fp, hbe, Ev.fp] using hbl
      by_contra hne
      rcases hHadm.wf.co_total w2 wl0 hw2 hwl1 ⟨R, hwl2', hwl2⟩ (fun e => hne (congrArg H.wv e)) with h1 | h1
      · exact hlast wl0 hwl1 hwl2 h1
      · exact hwl3 w2 hw2 hwl2' h1
    · rw [hsl] at hp
      simp [Exec.grant?, Option.elim, Exec.acc?, hbe, Op.withVal, Op.answers, Cond.eval, Val.phase, hsl] at hp ⊢
      omega
  · -- thread 0's wait of round `m` on `empty[m % 2]`: every reader's arrivals of the earlier rounds are done
    obtain rfl := KLaunch.line_th_eq (ht.trans ht0.symm)
    have hw2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    obtain ⟨iF, iE, cE, AF, AE, hiF, hiE, hAF, hAE, hR⟩ := hringH (m % 2) hw2
    obtain ⟨v0, v1, c, i, u0, w0, u, w, xs, ys, ls, -, hxs, hpre0, -, -⟩ := hsum t
    have hmn : m < n % 2 ^ 32 := by
      have := hpre0.length_le
      simp only [recs, ht, ↓reduceIte, List.length_append, base_length, rounds_length pR_length, List.length_cons,
        List.length_nil] at this hxs
      simp only [pl, ↓reduceIte] at this
      omega
    have hk : ∀ q, ¬waitE H (m % 2) () (m / 2) q := by
      rintro q ⟨t', ht', v, hq⟩
      have hq' := hXev q _ _ _ _ hq
      obtain rfl := KLaunch.line_th_eq (ht'.trans ht.symm)
      rw [show 2 * (m / 2) + m % 2 = m by omega, Nat.add_zero] at hq'
      exact hb.1 ((ev_shape hd hB2 hB hrun).acc_unique hx.upTo hq' hbe ▸ q.2)
    have hall : ∀ (k' : Rd B p n allocs) u', u' < m / 2 →
        ∃ a ∈ AE, reader H dflt a = k' ∧ useOf H a = u' := by
      intro k' u' hu'
      obtain ⟨v0', v1', c', i', u0', w0', u2, w2, xs', ys', ls', -, -, hpre', -, hor'⟩ := hsum k'.1
      -- its records reach its arrival of round `2u' + m % 2`: exited, or waiting at round `m` or later
      have hreach : 26 + 18 * (2 * u' + m % 2) < (runs k'.1).length := by
        rcases hor' with ⟨hyl, hfull'⟩ | ⟨b', i'', k'', y, hb', hbe', hrk'⟩
        · rw [hfull']
          simp only [recs, k'.2, ↓reduceIte, List.length_append, base_length, rounds_length cR_length,
            List.length_cons, List.length_nil] at hyl ⊢
          simp only [pl, k'.2, ↓reduceIte]
          omega
        · obtain ⟨t'', i3, k3, y3, h', hcs'⟩ := block_cases hd hB2 hB hrun hx.upTo hb'.2.1
          rw [hbe'] at h'
          obtain ⟨rfl, h2, rfl, rfl⟩ := Event.own.inj h'
          obtain ⟨-, rfl⟩ := Prod.mk.inj h2
          have hl3 := hx.upTo.own_lt hbe'
          rw [hrk] at hrk'
          rcases hcs' with ⟨-, ⟨-, h0, -⟩ | ⟨-, h0, -⟩⟩ | ⟨h1, -⟩ | ⟨-, -, m', rfl, h0, -⟩
          · omega
          · omega
          · exact absurd h1 k'.2
          · omega
      have hlen' := hpre'.length_le
      simp only [recs, k'.2, ↓reduceIte, List.length_append, base_length, rounds_length cR_length,
        List.length_cons, List.length_nil] at hlen'
      simp only [pl, k'.2, ↓reduceIte] at hlen'
      have hb1 : (base k'.1.2 v0' v1' c' ((launch B p n allocs).env d k'.1.1 k'.1.2) i' u0' w0' u2 w2).length = 11 := by
        rw [base_length]; simp [pl, k'.2]
      obtain ⟨a, ha⟩ : ∃ a, ys'[2 * u' + m % 2]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hmw : (2 * u' + m % 2) % 2 = m % 2 := by omega
      obtain ⟨ar, har⟩ := ev_of_rec hd hB2 hB hrun hx (t := k'.1) (i := 26 + 18 * (2 * u' + m % 2))
        (x := .acc ⟨(mb "empty" (m % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) a.2.2.2.2⟩)
        (by rw [prefix_get hpre' hreach, show 26 + 18 * (2 * u' + m % 2) = 11 + (18 * (2 * u' + m % 2) + 15) by omega,
              ← hb1]
            simp only [recs, k'.2, ↓reduceIte]
            rw [← List.append_assoc, get_rounds cR_length ha (by norm_num)]; simp only [cR, hmw]; rfl)
      have hD := hdone ar k'.1 _ _ _ har fun b' i'' k'' y hb' hb'e hpos => by
        obtain ⟨t'', i3, k3, y3, h', hcs'⟩ := block_cases hd hB2 hB hrun hx.upTo hb'
        rw [hb'e] at h'
        obtain ⟨rfl, h2, rfl, rfl⟩ := Event.own.inj h'
        obtain ⟨-, rfl⟩ := Prod.mk.inj h2
        rw [hrk]
        rcases hcs' with ⟨-, ⟨-, h0, -⟩ | ⟨-, h0, -⟩⟩ | ⟨h1, -⟩ | ⟨-, -, m', rfl, h0, -⟩
        · omega
        · omega
        · exact absurd h1 k'.2
        · rw [h0]; omega
      refine ⟨⟨ar, hD⟩, (hAE _).2 ⟨k'.1, k'.2, 2 * u' + m % 2, a.2.2.2.2, hmw, hperf.own har⟩,
        reader_own H (hperf.own har) k'.2, ?_⟩
      rw [useOf_own H (hperf.own har)]
      simp only
      omega
    have hcard := hR.no_hang_empty hHadm hk hall
    have hl0 : H.In iE (.byte "empty" (some (0, none)) (8 * (m % 2))) := by
      simp [Exec.In, Exec.fp, hiE, Ev.fp]; exact byte_mb _ _
    obtain ⟨⟨wl, hwl1, hwl2, hwl3⟩, -⟩ := MbWord.last hHadm hR.empty hl0
    refine ⟨.mbar (MbState.after cE.1 (cE.1 * (m / 2))), rfl,
      ⟨wl, _, by simp [Exec.In, Exec.fp, hbe, Ev.fp]; exact byte_mb _ _, hwl1, hwl2, hwl3⟩,
      fun w' l hbl hw' hwl' hlast => ?_, ?_⟩
    · have hl : l ∈ mb "empty" (m % 2) := by simpa [Exec.In, Exec.fp, hbe, Ev.fp] using hbl
      have hlE : H.In iE l := by simpa [Exec.In, Exec.fp, hiE, Ev.fp] using hl
      rw [(MbWord.last hHadm hR.empty hlE).2 w' hw' hwl' hlast, hcard]
    · simp only [Exec.grant?, Option.elim, Exec.acc?, hbe, Option.map_some, Op.withVal, Op.answers, Op.mapR]
      exact parity_after cE.2.1 (m / 2)
  · -- a reader's wait of round `m` on `full[m % 2]`: thread 0's arrivals of the rounds up to `m` are done
    have hw2 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    obtain ⟨iF, iE, cE, AF, AE, hiF, hiE, hAF, hAE, hR⟩ := hringH (m % 2) hw2
    obtain ⟨v0, v1, c, i, u0, w0, u, w, xs, ys, ls, -, hys, hpre1, -, -⟩ := hsum t
    have hmn : m < n % 2 ^ 32 := by
      have := hpre1.length_le
      simp only [recs, ht, ↓reduceIte, List.length_append, base_length, rounds_length cR_length, List.length_cons,
        List.length_nil] at this hys
      simp only [pl, ht, ↓reduceIte] at this
      omega
    obtain ⟨v0', v1', c', i', u0', w0', u', w', xs', ys', ls', -, -, hpre0, -, hor0⟩ := hsum t0
    have hb0 : (base 0 v0' v1' c' ((launch B p n allocs).env d t0.1 0) i' u0' w0' u' w').length = 15 := by
      rw [base_length]; rfl
    have hk : ∀ q, ¬waitF H (m % 2) ⟨t, ht⟩ (m / 2) q := by
      rintro q ⟨v, hq⟩
      have hq' := hXev q _ _ _ _ hq
      rw [show 2 * (m / 2) + m % 2 = m by omega, ← par1] at hq'
      exact hb.1 ((ev_shape hd hB2 hB hrun).acc_unique hx.upTo hq' hbe ▸ q.2)
    have hall : ∀ (k' : Unit) u', u' ≤ m / 2 → ∃ a ∈ AF, (fun _ => ()) a = k' ∧ useOf H a = u' := by
      intro k' u' hu'
      -- thread 0's records reach its arrival of round `2u' + m % 2`: exited, or waiting at a later round
      have hreach : 30 + 18 * (2 * u' + m % 2) < (runs t0).length := by
        rcases hor0 with ⟨hxl, hfull0⟩ | ⟨b', i'', k'', y, hb', hbe', hrk'⟩
        · rw [hfull0]
          simp only [recs, ht0, ↓reduceIte, List.length_append, base_length, rounds_length pR_length,
            List.length_cons, List.length_nil] at hxl ⊢
          simp only [pl, ↓reduceIte]
          omega
        · obtain ⟨t'', i3, k3, y3, h', hcs'⟩ := block_cases hd hB2 hB hrun hx.upTo hb'.2.1
          rw [hbe'] at h'
          obtain ⟨rfl, h2, rfl, rfl⟩ := Event.own.inj h'
          obtain ⟨-, rfl⟩ := Prod.mk.inj h2
          have hl3 := hx.upTo.own_lt hbe'
          rw [hrk] at hrk'
          rcases hcs' with ⟨-, ⟨-, h0, -⟩ | ⟨-, h0, -⟩⟩ | ⟨-, -, m', rfl, h0, -⟩ | ⟨h1, -⟩
          · omega
          · omega
          · omega
          · exact absurd ht0 h1
      rw [ht0] at hpre0
      have hlen0 := hpre0.length_le
      simp only [recs, ↓reduceIte, List.length_append, base_length, rounds_length pR_length,
        List.length_cons, List.length_nil] at hlen0
      simp only [pl, ↓reduceIte] at hlen0
      obtain ⟨a, ha⟩ : ∃ a, xs'[2 * u' + m % 2]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hmw : (2 * u' + m % 2) % 2 = m % 2 := by omega
      obtain ⟨ar, har⟩ := ev_of_rec hd hB2 hB hrun hx (t := t0) (i := 30 + 18 * (2 * u' + m % 2))
        (x := .acc ⟨(mb "full" (m % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) a.2.2⟩)
        (by rw [prefix_get hpre0 hreach, show 30 + 18 * (2 * u' + m % 2) = 15 + (18 * (2 * u' + m % 2) + 15) by omega]
            rw (occs := .pos [1]) [← hb0]
            simp only [recs, ↓reduceIte]
            rw [← List.append_assoc, get_rounds pR_length ha (by norm_num)]; simp only [pR, hmw]; rfl)
      have hD := hdone ar t0 _ _ _ har fun b' i'' k'' y hb' hb'e hpos => by
        obtain ⟨t'', i3, k3, y3, h', hcs'⟩ := block_cases hd hB2 hB hrun hx.upTo hb'
        rw [hb'e] at h'
        obtain ⟨rfl, h2, rfl, rfl⟩ := Event.own.inj h'
        obtain ⟨-, rfl⟩ := Prod.mk.inj h2
        rw [hrk]
        rcases hcs' with ⟨-, ⟨-, h0, -⟩ | ⟨-, h0, -⟩⟩ | ⟨-, -, m', rfl, h0, -⟩ | ⟨h1, -⟩
        · omega
        · omega
        · rw [h0]; omega
        · exact absurd ht0 h1
      refine ⟨⟨ar, hD⟩, (hAF _).2 ⟨t0, ht0, 2 * u' + m % 2, a.2.2, hmw, hperf.own har⟩, rfl, ?_⟩
      rw [useOf_own H (hperf.own har)]
      simp only
      omega
    have hcard := hR.no_hang_full hHadm hk hall
    have hl0 : H.In iF (.byte "full" (some (0, none)) (8 * (m % 2))) := by
      simp [Exec.In, Exec.fp, hiF, Ev.fp]; exact byte_mb _ _
    obtain ⟨⟨wl, hwl1, hwl2, hwl3⟩, hval⟩ := MbWord.last hHadm hR.full hl0
    refine ⟨.mbar (MbState.after c1.1 (c1.1 * (m / 2 + 1))), rfl,
      ⟨wl, _, by simp [Exec.In, Exec.fp, hbe, Ev.fp]; exact byte_mb _ _, hwl1, hwl2, hwl3⟩,
      fun w' l hbl hw' hwl' hlast => ?_, ?_⟩
    · have hl : l ∈ mb "full" (m % 2) := by simpa [Exec.In, Exec.fp, hbe, Ev.fp] using hbl
      have hlF : H.In iF l := by simpa [Exec.In, Exec.fp, hiF, Ev.fp] using hl
      rw [(MbWord.last hHadm hR.full hlF).2 w' hw' hwl' hlast, hcard]
    · simp only [Exec.grant?, Option.elim, Exec.acc?, hbe, Option.map_some, Op.withVal, Op.answers, par1, Op.mapR]
      exact parity_after c1.2.1 (m / 2 + 1)

end Hang

/-- **The ring is safe** (`Prog.Safe`), for every launch `no_fault` covers (one CTA of 2 to 1024 threads whose pointer
names `B` 4-byte-aligned words inside an allocation) and every `n`: it is defined (`defined`), no thread's run is longer
than `2·(40·2^32 + 100) + 1` records (`ends`), nothing done is faulty (`no_fault`), and it does not hang
(`not_hangs`). -/
theorem safe {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc} (hB2 : 2 ≤ B)
    (hℓ : (launch B p n allocs).Admits d) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A')
    (hp : p = A'.base + off) (ho : off + 4 * B ≤ A'.size) (hal : p % 4 = 0) :
    ((launch B p n allocs).prog d).Safe := by
  have hB := (KLaunch.line_shape hℓ).2.2.2
  exact ⟨defined hd hℓ hB2 hA hp ho hal,
    ⟨2 * (40 * 2 ^ 32 + 100) + 1, fun _ ⟨hrun, _⟩ _ _ hx hadm => ⟨fun th => let ⟨_, g⟩ := hrun th; ends hd hB2 hB th g,
      fun h => no_fault hd hℓ hB2 hA hp ho hal hrun hx hadm (.inl h),
      fun _ => no_fault hd hℓ hB2 hA hp ho hal hrun hx hadm⟩⟩,
    not_hangs hd hB2 hB⟩

end Lachesis.RingKernel
