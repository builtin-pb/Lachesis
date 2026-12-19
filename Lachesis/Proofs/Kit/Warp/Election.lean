import Proofs.Kit.Warp.Visits

/-!
# One elected lane per warp

At any `elect.sync` meeting the instance is nonempty, even in a speculative suffix of
a stalled run. Its lowest present lane supplies the winning lane id. On the way to any
later election that supplier must already have passed the earlier one. Its saved id
then determines its offer. This argument needs neither admission nor a complete warp
at an election, just agreement of meeting sites.
-/

namespace Lachesis.Warp

open Lachesis.Front

variable {d : KDecoded} {ℓ : KLaunch} {C : Cert}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {c w m n x y : Nat} {ins : Offers}

def electedLane (ins : Offers) : Option Nat :=
  (List.finRange 32).findSome? fun j => (ins j).map (·.arg)

theorem elect_facts {env : Env Reg Loc} {s s' : TState Reg} {r : StepOut Loc}
    {dst pred : Reg} {mask : Src Reg} {mt : Meet}
    (h : Instr.step env s (.elect dst pred mask) (mt, x) = some (r, s')) :
    x < 32 ∧ (s.elected = none ∨ s.elected = some x) ∧
    MeetR r (env.meet s.meets) ⟨s.pc, x⟩ mt.1 ∧
    (∀ l o ins, MeetR r l o ins → o.arg = x) ∧
    (s'.fault = false → ∀ u, electedLane mt.1 = some u → s'.elected = some u ∧
      s'.regs = ((s.set dst u).set pred (if u = env.lane.val then 1 else 0)).regs) := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at h
  obtain ⟨_, hx, _, hg, hs⟩ := h
  simp only [Env.lanes, bits, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hx
  refine ⟨hx.1, hg, ?_⟩
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
  obtain ⟨_, _, _, _, _, _, hs⟩ := hs
  split at hs <;> cases hs <;> refine ⟨⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro l o ins ⟨k, j, h⟩
    rcases k with _ | _ | k <;> rcases j with _ | _ | j <;>
      simp [syncEvs, meetEv] at h
    exact congrArg Offer.arg h.2.1.symm
  · intro _ u hu
    unfold electedLane at hu
    simp only [hu, Option.getD_some]
    exact ⟨rfl, rfl⟩
  · rintro l o ins ⟨k, j, h⟩
    rcases k with _ | k <;> rcases j with _ | j <;> simp [meetEv] at h
    exact congrArg Offer.arg h.2.1.symm
  · simp

private def AtElect (d : KDecoded) (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (c w m : Nat) (ins : Offers) : Prop :=
  ∃ t i k j o g dst pred mask, ownAt runs t i k j = some (.meet (.meet c w m) o ins) ∧
    d.body[o.site]? = some (g, .elect dst pred mask)

private def Chosen (d : KDecoded) (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (c w m x : Nat) : Prop :=
  ∃ ins, AtElect (ℓ := ℓ) d runs c w m ins ∧ electedLane ins = some x

private theorem exists_first (hr : (ℓ.prog d).Runs runs) (h : AtElect (ℓ := ℓ) d runs c w m ins) :
    ∃ x, electedLane ins = some x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := h
  obtain ⟨q, o, hq⟩ := met_own hr.2.1 (meetIn_of_ownAt hm)
  cases hh : electedLane ins with
  | some x => exact ⟨x, rfl⟩
  | none =>
    have := List.findSome?_eq_none_iff.1 hh q (List.mem_finRange q)
    simp [hq] at this

private theorem first_unique (hr : (ℓ.prog d).Runs runs)
    (h : Chosen (ℓ := ℓ) d runs c w m x) (h' : Chosen (ℓ := ℓ) d runs c w m y) : x = y := by
  obtain ⟨ins, ⟨_, _, _, _, _, _, _, _, _, hm, _⟩, hx⟩ := h
  obtain ⟨ins', ⟨_, _, _, _, _, _, _, _, _, hm', _⟩, hy⟩ := h'
  rw [met_eq hr.2.1 (meetIn_of_ownAt hm) (meetIn_of_ownAt hm'), hy] at hx
  exact (Option.some.inj hx).symm

/-- The selected supplier is an actual election step of a lane in this warp. -/
private theorem supplier (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs) (h : Chosen (ℓ := ℓ) d runs c w m x) :
    x < 32 ∧ ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, t.1.val = c ∧ t.2.val / 32 = w ∧
      ∃ i s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start ((runs t).take i) s ∧
        s.fault = false ∧ s.meets = m ∧ (s.elected = none ∨ s.elected = some x) := by
  obtain ⟨ins, ⟨_, _, _, _, _, g, dst, pred, mask, hm, hcode⟩, hx⟩ := h
  obtain ⟨q, _, hq⟩ := List.exists_of_findSome?_eq_some hx
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hq
  obtain ⟨t, i, k, j, ins', hm', _⟩ := (hr.2.1 _ _ _ _ _ _ _ hm q o).1 ho
  have hsite := (meet_sites hc hb hr hP hm hm').1
  rw [hsite] at hcode
  obtain ⟨r, hri, hj⟩ := Option.bind_eq_some_iff.1 hm'
  obtain ⟨s, s', hpre, hv⟩ := valid_prefix (hr.1 t).choose_spec hri
  obtain ⟨hf, g', a, he, hF⟩ := stepFacts hv
  have hmeet : MeetR r (.meet c w m) o ins' := ⟨k, j, hj⟩
  obtain ⟨_, hg, hl, hp, _⟩ := hF.meet _ _ _ hmeet
  rw [env_meet, Loc.meet.injEq] at hl
  rw [hp, ← env_code (d := d) t, he] at hcode
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcode)
  unfold Valid at hv
  rw [he] at hv
  rcases post_of_step hv with ⟨-, ⟨mt, y⟩, hs⟩ | ⟨hg', _⟩
  · obtain ⟨hy, hchosen, _, ho, _⟩ := elect_facts hs
    rw [ho _ _ _ hmeet]
    exact ⟨hy, t, hl.1.symm, hl.2.1.symm, i, s, hpre, hf, hl.2.2.symm, hchosen⟩
  · rw [hg'] at hg
    cases hg

private theorem isElect_true {a : Instr Reg} (h : isElect a = true) :
    ∃ d p mm, a = .elect d p mm := by cases a <;> simp_all [isElect]

private theorem retained (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs) (h : Chosen (ℓ := ℓ) d runs c w m x)
    (hprev : ∀ k, k < n → m ≤ k → ∀ y, Chosen (ℓ := ℓ) d runs c w k y → x = y)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} (ht : t.1.val = c) (hw : t.2.val / 32 = w)
    {rs : List (StepOut Loc)} {s sf : TState Reg}
    (hrun : Run ((ℓ.prog d).env t) s rs sf) (hsub : ∀ r ∈ rs, r ∈ runs t)
    (hf : sf.fault = false) (hle : sf.meets ≤ n)
    (hs : m < s.meets → s.elected = some x) : m < sf.meets → sf.elected = some x := by
  induction rs generalizing s with
  | nil => subst hrun; exact hs
  | cons r rs ih =>
    obtain ⟨s1, hv, hrun⟩ := hrun
    obtain ⟨hf1, hle1⟩ := run_le hrun hf
    obtain ⟨_, g, a, hcode, hF⟩ := stepFacts hv
    have hstep := hF.meets hf1
    obtain ⟨i, hri⟩ := List.mem_iff_getElem?.1 (hsub r (by simp))
    refine ih hrun (fun r h => hsub r (List.mem_cons_of_mem _ h)) ?_
    intro hm1
    have hstore {o : Offer} {ins : Offers} (hm : MeetR r (((ℓ.prog d).env t).meet s.meets) o ins) :
        ∃ k j, ownAt runs t i k j = some (.meet (.meet c w s.meets) o ins) := by
      obtain ⟨k, j, hj⟩ := hm
      exact ⟨k, j, by simpa [ownAt, hri, env_meet, ht, hw] using hj⟩
    by_cases hskip : g.eval ((ℓ.prog d).env t) s ≠ some true ∨ isElect a = false
    · rw [hF.elected hf1 hskip]
      apply hs
      by_contra h0
      split at hstep
      · next hh =>
        obtain rfl : m = s.meets := by omega
        obtain ⟨o, ins, hm⟩ := hF.fires hh.1 hh.2
        obtain ⟨_, _, hm'⟩ := hstore hm
        obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, he, hline⟩, _⟩ := h
        rw [(meet_sites hc hb hr hP he hm').1, (hF.meet _ _ _ hm).2.2.2.1, ← env_code (d := d) t, hcode] at hline
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hline)
        cases hskip.resolve_left (not_not_intro hh.1)
      · omega
    push Not at hskip
    obtain ⟨hg, harg⟩ := hskip
    obtain ⟨dst, pred, mask, rfl⟩ := isElect_true (by simpa using harg)
    have hmask : (Instr.elect dst pred mask).mask.isSome = true := rfl
    simp only [hg, hmask, and_self, ↓reduceIte] at hstep
    unfold Valid at hv
    rw [hcode] at hv
    rcases post_of_step hv with ⟨-, ⟨mt, y⟩, he⟩ | ⟨hg', _⟩
    · obtain ⟨_, _, hm, _, hresult⟩ := elect_facts he
      obtain ⟨k, j, hm'⟩ := hstore hm
      have hE : AtElect (ℓ := ℓ) d runs c w s.meets mt.1 :=
        ⟨t, i, k, j, _, g, dst, pred, mask, hm', hcode⟩
      obtain ⟨z, hz⟩ := exists_first hr hE
      rw [hprev s.meets (by omega) (by omega) z ⟨_, hE, hz⟩]
      exact (hresult hf1 z hz).1
    · rw [hg'] at hg
      cases hg

private theorem chosen_unique (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs) (h : Chosen (ℓ := ℓ) d runs c w m x)
    (hm : m ≤ n) (h' : Chosen (ℓ := ℓ) d runs c w n y) : x = y := by
  induction n using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rcases hm.eq_or_lt with rfl | hlt
    · exact first_unique hr h h'
    obtain ⟨_, t, ht, hw, i, s, hrun, hf, hs, hchoice⟩ := supplier hc hb hr hP h'
    have he := retained hc hb hr hP h (fun k hk hmk y h => ih k hk hmk h) ht hw hrun
      (fun r hr => List.mem_of_mem_take hr) hf hs.le (by intro h; exact (Nat.not_lt_zero _ h).elim)
      (by omega)
    rw [he] at hchoice
    exact Option.some.inj (hchoice.resolve_left (by simp))

private theorem warp_choice (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs) (c w : Nat) :
    ∃ q : Fin 32, ∀ n y, Chosen (ℓ := ℓ) d runs c w n y → y = q.val := by
  by_cases h : ∃ m x, Chosen (ℓ := ℓ) d runs c w m x
  · obtain ⟨m, x, h⟩ := h
    refine ⟨⟨x, (supplier hc hb hr hP h).1⟩, ?_⟩
    intro n y hy
    rcases le_total m n with hmn | hnm
    · exact (chosen_unique hc hb hr hP h hmn hy).symm
    · exact chosen_unique hc hb hr hP hy hnm h
  · exact ⟨0, fun n y hy => (h ⟨n, y, hy⟩).elim⟩

/-- One winner per full warp determines the predicate written at every successful election.
Only the local step is required to be unfaulted, so the theorem applies to stalled runs too. -/
def Elections (ℓ : KLaunch) (d : KDecoded) (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool) : Prop :=
  ∀ {t} {i : Nat} {s s' : TState Reg} {r g dst pred mask mt},
    (runs t)[i]? = some r →
    d.body[s.pc]? = some (g, .elect dst pred mask) →
    Instr.step ((ℓ.prog d).env t) s (.elect dst pred mask) mt = some (r, s') →
    s'.fault = false →
    ∃ x < 32, s'.elected = some x ∧ (wins t = true ↔ x = t.2.val % 32) ∧
      s'.regs = ((s.set dst x).set pred (if wins t then 1 else 0)).regs

theorem winners (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hw : ℓ.nthreads % 32 = 0) (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs) :
    ∃ wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool,
      (∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃! u : Fin ℓ.nctas × Fin ℓ.nthreads,
        u.1 = t.1 ∧ u.2.val / 32 = t.2.val / 32 ∧ wins u) ∧ Elections ℓ d runs wins := by
  choose W hW using warp_choice hc hb hr hP
  refine ⟨fun t => (W t.1 (t.2.val / 32)).val == t.2.val % 32, ?_, ?_⟩
  · intro t
    let q := W t.1 (t.2.val / 32)
    have hq := q.isLt
    have ht := t.2.isLt
    let u : Fin ℓ.nctas × Fin ℓ.nthreads := (t.1, ⟨32 * (t.2.val / 32) + q.val, by omega⟩)
    have he : u.2.val / 32 = t.2.val / 32 := by simp only [u]; omega
    refine ⟨u, ⟨rfl, he, ?_⟩, ?_⟩
    · simp only [he, beq_iff_eq]
      change q.val = (32 * (t.2.val / 32) + q.val) % 32
      omega
    · rintro v ⟨h1, h2, hv⟩
      simp only [h1, h2, beq_iff_eq] at hv
      change q.val = v.2.val % 32 at hv
      exact Prod.ext h1 (Fin.ext (by simp only [u]; omega))
  · intro t i s s' r g dst pred mask mt hi hcode hstep hf
    obtain ⟨mt, x⟩ := mt
    obtain ⟨_, _, ⟨k, j, hm⟩, _, he⟩ := elect_facts hstep
    have helect : AtElect (ℓ := ℓ) d runs t.1 (t.2.val / 32) s.meets mt.1 :=
      ⟨t, i, k, j, ⟨s.pc, x⟩, g, dst, pred, mask, by simpa [ownAt, hi, env_meet] using hm, hcode⟩
    obtain ⟨y, hy⟩ := exists_first hr helect
    have hwinner := hW t.1 (t.2.val / 32) s.meets y ⟨_, helect, hy⟩
    obtain ⟨he', hregs⟩ := he hf y hy
    refine ⟨y, by rw [hwinner]; exact Fin.isLt _, he', by simp only [hwinner, beq_iff_eq], ?_⟩
    rw [hregs, hwinner]
    simp only [beq_iff_eq]
    rfl

end Lachesis.Warp
