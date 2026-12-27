import Kernels.AllReduce.SharedCells

/-! # Order on the norm's dynamic rows

A thread reads only its own words. Program order suffices for the sum.
For the two other rows the group wait reports completion of the copy,
with two commits for the first wait and one for the second. -/

namespace Lachesis.AllReduce.History.DynamicRows
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
variable (D : H.DynamicRows) {t : S.Thread} {a e : H.E} {g d : ℕ}

theorem prior (h : D.load t g d e) : ∃ a, D.owner t g d a ∧ H.X.Cause a e := by
  obtain ⟨_,_,_,_,_,_,he⟩ := D.loads h
  by_cases hg : g=0
  · subst g
    obtain ⟨w,s,p⟩ := D.stored h
    obtain ⟨_,_,_,_,_,hw⟩ := D.sums s
    have base := (CausalPo.ordinary p (by simp [tcgen05,hw]) (by simp [tcgen05,he])).base
    refine ⟨w,.inl ⟨rfl,s⟩,base.reach.cause ?_ ?_ ?_ ?_⟩
    · exact H.ok.base_ne base
    · rw [proxy,hw]
    · rw [proxy,he]
    · rw [address_own hw,address_own he]; rfl
  · obtain ⟨i,f,a,w,_,_,c,hw,commits,p⟩ := D.waited h hg
    obtain ⟨_,_,⟨_,_,hi⟩,_,ha⟩ := D.copies c
    have complete : H.X.CompletedBy a w := by
      refine ⟨by rw [obj,acc?,ha]; rfl,.inr ⟨i,.cpAsync,
        ⟨by rw [issueOf,ha],by rw [asyncOp,hi]⟩,?_⟩⟩
      rw [TrackedByArm,hw]
      exact ⟨rfl,commits⟩
    have base := complete.reach.path
      (CausalPo.ordinary p (by simp [tcgen05,hw]) (by simp [tcgen05,he])).base
    refine ⟨a,.inr ⟨i,f,c⟩,base.cause ?_ ?_ ?_ ?_⟩
    · rintro rfl; rw [he] at ha; cases ha
    · simp only [proxy,ha,Op.operand?,asyncOp,hi]; rfl
    · rw [proxy,he]
    · rw [address_unit ha,address_own he]; rfl

include D in
theorem safe (κ : Option ℕ) (p : Option (ℕ × Option ℕ)) (o : ℕ) :
    ¬H.X.RaceAt (κ,.byte rowName p o) ∧ H.X.FedAt (κ,.byte rowName p o) := by
  constructor
  · rintro ⟨a,e,hw,hmem,hi,hn,ha,he,hu,hat,nc,_⟩
    have ne := ne_of_conflict hw hi hu hat
    rcases hmem with hr|hw'
    · obtain ⟨t,g,d,h⟩ := D.reads hr he
      obtain ⟨w,s,cause⟩ := D.prior h
      obtain rfl := D.unique s (D.load_cell h he) hw hi ha
      exact nc cause
    · obtain ⟨t,g,d,s,cell⟩ := D.write_cell hw hi ha
      exact ne (D.unique s cell hw' hn he).symm
  · intro e a hr _ _ he hw ha
    obtain ⟨t,g,d,h⟩ := D.reads hr he
    obtain ⟨w,s,cause⟩ := D.prior h
    have cell := D.load_cell h he
    have hmem := D.write_mem s cell
    obtain ⟨hw',ni,num,_⟩ := D.write_fp s cell.index
    by_cases ini : H.X.IsInit a
    · exact .inr (.inr ⟨w,hw',hmem,H.ok.wf.co_init a w ini hw' ⟨_,ha,hmem⟩
        (by rintro rfl; exact ni ini),by rintro rfl; exact (D.load_fp h).2.1 hw',cause⟩)
    obtain rfl := D.unique s cell hw ini ha
    exact .inl num

theorem from_owner (h : D.load t g d e) (s : D.owner t g d a) :
    ∀ l, H.X.In e l → H.X.rf a l e := by
  intro l hl
  obtain ⟨w,x,prior⟩ := D.prior h
  obtain rfl := D.owner_once s x
  obtain ⟨b,rf⟩ := H.ok.wf.rf_total e l (D.load_fp h).1 hl
  obtain ⟨hb,_,hb',_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have cell := D.load_cell h hl
  by_cases ini : H.X.IsInit b
  · obtain ⟨hw,ni,_⟩ := D.write_fp s cell.index
    exact (H.ok.no_read_init rf ini hw (D.write_mem s cell) ni
      (by rintro rfl; exact (D.load_fp h).2.1 hw) prior).elim
  obtain rfl := D.unique s cell hb ini hb'
  exact rf

end Lachesis.AllReduce.History.DynamicRows
