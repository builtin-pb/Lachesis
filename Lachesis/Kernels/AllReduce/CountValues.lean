import Kernels.AllReduce.CountTurns

/-! # The entering word values

At entry a due length the workspace has no use for can be any natural. Its bytes say exactly what its low 32 bits are. The induction for all calls uses this form throughout. -/

namespace Lachesis.AllReduce.History.Counter.Turns
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {r i j : Nat}
variable {B : H.Counter r} (T : B.Turns) {x w : H.E}

theorem previous (hx : T.read (j+1) i x) : ∃ w, T.write j i w := by
  obtain ⟨hi,t,_,_,_,he,cases⟩ := T.loads hx
  have rank := B.rank
  have tx : H.X.thOf x = some t := by simp [thOf,he]
  have lt : norm j r < t.1.val := by
    unfold norm
    rcases cases with ⟨eq,_⟩|⟨eq,_⟩ <;> simp only [push,norm] at eq <;> omega
  obtain ⟨u,eq,c,l⟩ := H.captain rank (lt.trans t.1.isLt)
  have prior : ∃ q k e, H.X.ev e = .own u q k .exit := by
    unfold norm at eq lt
    rcases cases with ⟨et,pg⟩|⟨et,_⟩
    · unfold push at et
      exact H.grid_exit tx pg (by omega) (by omega)
    · unfold norm at et
      exact H.norm_exit B.released tx (by omega) (by omega) (by omega)
  obtain ⟨_,_,_,exit⟩ := prior
  exact T.done eq c l exit i hi

private theorem low_word {m off v : Nat} (h : Starts S m off 4 v) :
    Starts S m off 4 (v % 2^32) := by
  intro b hb
  rw [h b hb]
  obtain rfl|rfl|rfl|rfl : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
  all_goals congr 1; omega

theorem first (hx : T.read 0 i x) : H.X.rv x = .num ((words C).getD i 0 % 2^32) := by
  have hi := (T.loads hx).1
  have len : i < (words C).length := by simp only [words, List.length_cons, List.length_nil]; omega
  obtain ⟨hr,_,fp,_⟩ := T.load hx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem len]
  refine globalBytes.read_init H.graph H.ok hr fp
    (low_word (H.contract.turns.2.2.2 _ B.rank i _ (List.getElem?_eq_getElem len)))
    (by exact Nat.mod_lt _ (Nat.two_pow_pos 32)) ?_
  intro l hl
  obtain ⟨y,rf⟩ := H.ok.wf.rf_total x l hr (by rw [In,fp]; exact hl)
  obtain ⟨hw,_,hy,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  rcases T.writes hi hl hw hy with init|⟨k,hk⟩
  · exact ⟨y,init,rf⟩
  · exact (H.ok.not_cause_rf rf (T.reading hx hk (Nat.zero_le _))).elim

/-- Every byte comes from the preceding rewrite. -/
theorem source (hx : T.read (j+1) i x) (hw : T.write j i w) :
    ∀ l, H.X.In x l → H.X.rf w l x := by
  have hi := (T.loads hx).1
  obtain ⟨hr,nw,fx,_⟩ := T.load hx
  obtain ⟨ww,ni,fw,_⟩ := T.store hw
  have ne : w ≠ x := fun e => nw (e ▸ ww)
  have cause := T.written hw hx (Nat.lt_succ_self _)
  intro l hl
  obtain ⟨y,rf⟩ := H.ok.wf.rf_total x l hr hl
  rw [In,fx] at hl
  have wl : H.X.In w l := by rw [In,fw]; exact hl
  obtain ⟨wy,_,yl,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  rcases T.writes hi hl wy yl with init|⟨k,hk⟩
  · exact (H.ok.no_read_init rf init ww wl ni ne cause).elim
  rcases lt_trichotomy k j with old|rfl|late
  · have co := T.co hk hw old
    have diff : w ≠ y := by rintro rfl; exact H.ok.wf.co_irrefl _ co
    exact (H.ok.no_read_overwritten rf ww wl diff ne cause co).elim
  · rw [T.once hw hk]; exact rf
  · exact (H.ok.not_cause_rf rf (T.reading hx hk late)).elim

/-- All pushes and norms read the host's entering values. -/
theorem value (hx : T.read j i x) :
    H.X.rv x = .num ((words (C.prior j)).getD i 0 % 2^32) := by
  induction j generalizing i x with
  | zero => rw [C.prior_zero]; exact T.first hx
  | succ j ih =>
    obtain ⟨w,hw⟩ := T.previous hx
    have val := T.update hw (fun _ _ h => ih h)
    obtain ⟨hr,_,fx,_⟩ := T.load hx
    obtain ⟨_,_,fw,_⟩ := T.store hw
    refine (H.ok.rv_eq hr (T.source hx hw) (fw.trans fx.symm)
      (.inr ⟨_,8,val,?_,?_⟩)).trans val
    · rw [fx]; exact globalBytes.eight H.graph
    · rw [fx,globalBytes.length]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem stored (hw : T.write j i w) :
    H.X.wv w = .num ((words (C.prior (j+1))).getD i 0 % 2^32) :=
  T.update hw fun _ _ h => T.value h

end Lachesis.AllReduce.History.Counter.Turns

#print axioms Lachesis.AllReduce.History.Counter.Turns.value
