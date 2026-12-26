import Kernels.MegaMoeEightGpus.LoadM

/-! # What the matrix unit takes from is the step's own fill -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **What the matrix unit takes from is the step's fill**, or the host's initial value was read. -/
theorem taken_from (TN : Sums W) (TA : ToldAll W) {c o : Nat} {e w : W.E} (h1 : 47104 ≤ o) (h2 : o < 228352) (hold : o < 114688 → ∀ x, W.H.IsMemOp x → W.H.In x (sm k c o) → ¬W.H.IsInit x → Old W x) (hrf : W.H.rf w (sm k c o) e) (hi : ¬W.H.IsInit e) :
    ∃ (j g : Nat) (t : Thread k) (i δ : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (a : AsyncOp), (3 ≤ j ∧ j ≤ 6) ∧ W.InStage t.1 g j o ∧ Takes W c g e t i δ i0 b a ∧ ∃ t' i' i0' b', Fills W c j g w t' i' i0' b' := by
  obtain ⟨hw, hr, hlw, hle⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨j, hj, ⟨_, _, _, _, _, -, F⟩ | ⟨t, i, δ, g, i0, b, a, q1, T⟩⟩ := stage_use TN TA hle hi (.inl hr) h1 h2 fun h => hold h _ (.inl hr) hle hi
  · exfalso
    rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.Reads, Exec.acc?, F.ev, h, Op.reads] at hr
  refine ⟨j, g, t, i, δ, i0, b, a, hj, q1, T, ?_⟩
  obtain ⟨x, u, iu, i1, b1, F, hin, hbc⟩ := take_covered TN TA T hj q1
  have hxw := (fill_mem F).1
  have p1 := fill_px F hin
  have p2 := take_px T hle
  have hne : x ≠ e := by rintro rfl; exact (take_mem T).2.1 hxw
  have hc : W.H.Cause x e := p1.cause p2 hne hbc
  by_cases hwx : w = x
  · subst hwx; exact ⟨u, iu, i1, b1, F⟩
  have over : ¬W.H.co w x := fun hco => W.ha.no_read_overwritten hrf hxw hin (fun e => hwx e.symm) hne hc hco
  by_cases hin0 : W.H.IsInit w
  · exact absurd (W.ha.wf.co_init _ _ hin0 hxw ⟨_, hlw, hin⟩ hwx) over
  obtain ⟨j', hj', ⟨t', i', i0', b', g', r1, F'⟩ | ⟨_, _, _, _, _, _, _, -, T'⟩⟩ := stage_use TN TA hlw hin0 (.inr hw) h1 h2 fun h => hold h _ (.inr hw) hlw hin0
  swap
  · exact absurd hw (take_mem T').2.1
  obtain ⟨rfl, hs⟩ := in_one hj' hj r1 q1
  have p3 := fill_px F' hlw
  rcases Nat.lt_trichotomy g' g with h | rfl | h
  · exfalso
    have h3 : W.H.Cause w x := p3.cause p1 hwx (fill_fill TN TA F' F h hs)
    rcases W.ha.wf.co_total _ _ hw hxw ⟨_, hlw, hin⟩ hwx with h5 | h5
    · exact over h5
    · exact W.ha.cohCause _ _ (.inr (.inl h5)) h3
  · exact ⟨t', i', i0', b', F'⟩
  · exfalso
    have hne' : e ≠ w := by rintro rfl; exact (take_mem T).2.1 hw
    exact W.ha.not_cause_rf hrf (p2.cause p3 hne' (take_fill TN TA T F' h hs.symm))

/-- **What two readings of a stage of scales in one step find** comes from one write. -/
theorem scale_one (TN : Sums W) (TA : ToldAll W) {t : Thread k} {i i' : Nat} {e e' i0 i0' w w' : W.E} {b b' : Access Loc W.E .unit} {c o : Nat}
    (h : W.H.ev e = .unit i0 b) (hi : W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true)))
    (h' : W.H.ev e' = .unit i0' b') (hi' : W.H.ev i0' = .own t (t, i') 0 (.issue (.tcCp true)))
    (hg : stp W t i = stp W t i') (h1 : 219136 ≤ o) (h2 : o < 228352)
    (hr : W.H.rf w (sm k c o) e) (hr' : W.H.rf w' (sm k c o) e') : w = w' := by
  obtain ⟨-, -, hl, -⟩ := W.ha.wf.rf_wf _ _ _ hr
  obtain ⟨-, -, hl', -⟩ := W.ha.wf.rf_wf _ _ _ hr'
  obtain ⟨j, g, u, iu, δ, i1, b1, a1, hj, r1, T, _, _, _, _, F⟩ := taken_from TN TA (by omega) h2 (by omega) hr (unit_new h)
  obtain ⟨j', g', u', iu', δ', i1', b1', a1', hj', r1', T', _, _, _, _, F'⟩ := taken_from TN TA (by omega) h2 (by omega) hr' (unit_new h')
  obtain ⟨rfl, hs⟩ := in_one hj hj' r1 r1'
  have same : ∀ {e i0 i1 : W.E} {b b1 : Access Loc W.E .unit} {u : Thread k} {i iu : Nat} {a : AsyncOp}, W.H.ev e = .unit i0 b → W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true)) → W.H.ev e = .unit i1 b1 → W.H.ev i1 = .own u (u, iu) 0 (.issue a) → u = t ∧ iu = i := fun {e i0 i1 b b1 u i iu a} g1 g2 g3 g4 => by
    have : i0 = i1 := by
      have a1 : W.H.issueOf e = some i0 := by simp [Exec.issueOf, g1]
      have a2 : W.H.issueOf e = some i1 := by simp [Exec.issueOf, g3]
      exact Option.some.inj (a1.symm.trans a2)
    subst this
    have := g4.symm.trans g2; cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := same h hi T.ev T.issue
  obtain ⟨rfl, rfl⟩ := same h' hi' T'.ev T'.issue
  obtain rfl : g = g' := by have := T.step; have := T'.step; omega
  exact fill_one TN TA F F' hl hl' (by omega)

/-- **What is read of the stages' scales is a number.** -/
theorem scale_num (TN : Sums W) (TA : ToldAll W) (B : FedNums W) {c o : Nat} {e w : W.E} (h1 : 114688 ≤ o) (h2 : o < 228352) (hr : W.H.rf w (sm k c o) e) (hi : ¬W.H.IsInit e) : ∃ n, W.H.wv w = .num n := by
  obtain ⟨j, g, u, iu, δ, i1, b1, a1, hj, r1, T, t', i', i0', b', F⟩ := taken_from TN TA (by omega) h2 (by omega) hr hi
  exact UseL.num (o := o) B ⟨j, hj, .inl ⟨t', i', i0', b', g, (stage_pair TN T.who.2.2 (take_told T) (fill_told F) _ _).1 r1, F⟩⟩ (fill_mem F).1
end World
end Lachesis.MegaMoeEightGpus
