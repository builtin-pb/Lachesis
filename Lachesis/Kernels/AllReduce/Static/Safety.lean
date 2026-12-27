import Kernels.AllReduce.Static.Access
import Kernels.AllReduce.Static.Word

/-! # All reads of a subtotal see its unique writer -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)
    {o : Option Nat} {c b : Nat} {a e : H.E}

include aligned K

private theorem writer (hw : H.X.Writes a) (ni : ¬H.X.IsInit a)
    (ha : H.X.In a (o,.byte warpName (some (c,none)) b)) :
    ∃ t ht, WarpStore N t ht a := by
  obtain ⟨t,ht,s|r⟩ := static_at P aligned K N ha ni (.inr hw)
  · exact ⟨t,ht,s⟩
  · exact (r.not_write hw).elim

private theorem reader (hr : H.X.Reads e) (ni : ¬H.X.IsInit e)
    (he : H.X.In e (o,.byte warpName (some (c,none)) b)) :
    ∃ u hu, WarpFetch N u hu e := by
  obtain ⟨u,hu,s|r⟩ := static_at P aligned K N he ni (.inl hr)
  · exact (s.not_read hr).elim
  · exact ⟨u,hu,r⟩

include N in
theorem static_safe (o : Option Nat) (c b : Nat) :
    ¬H.X.RaceAt (o,.byte warpName (some (c,none)) b) ∧
      H.X.FedAt (o,.byte warpName (some (c,none)) b) := by
  constructor
  · rintro ⟨a,e,hw,hm,ni,nj,ha,he,hu,hat,nc,_⟩
    have ne := ne_of_conflict hw ni hu hat
    obtain ⟨_,_,s⟩ := writer P aligned K N hw ni ha
    rcases hm with hr|hw'
    · obtain ⟨_,_,r⟩ := reader P aligned K N hr nj he
      obtain ⟨_,_,z,_,_,_,w,fp,cause⟩ := r.prior aligned K
      have hz : H.X.In z (o,.byte warpName (some (c,none)) b) := by rw [In,fp]; exact he
      exact nc ((w.unique s aligned hz ha) ▸ cause)
    · obtain ⟨_,_,s'⟩ := writer P aligned K N hw' nj he
      exact ne (s.unique s' aligned ha he)
  · intro e a hr ni _ he hw ha
    obtain ⟨_,_,r⟩ := reader P aligned K N hr ni he
    obtain ⟨_,_,z,_,_,_,w,fp,cause⟩ := r.prior aligned K
    have hz : H.X.In z (o,.byte warpName (some (c,none)) b) := by rw [In,fp]; exact he
    by_cases init : H.X.IsInit a
    · exact .inr (.inr ⟨z,w.write,hz,H.ok.wf.co_init a z init w.write ⟨_,ha,hz⟩
        (by rintro rfl; exact not_init_own w.2 init),
        by rintro rfl; exact r.not_write w.write,cause⟩)
    obtain ⟨_,_,s⟩ := writer P aligned K N hw init ha
    exact .inl ⟨_,s.value⟩

theorem static_rf {t u : S.Thread} {ht : 8 ≤ t.1.val%16} {hu : 8 ≤ u.1.val%16}
    (s : WarpStore N t ht a) (r : WarpFetch N u hu e)
    (fp : H.X.fp a = H.X.fp e) (prior : H.X.Cause a e) :
    ∀ l, H.X.In e l → H.X.rf a l e := by
  intro l hl
  have ha : H.X.In a l := by rw [In,fp]; exact hl
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total e l r.read hl
  obtain ⟨hw,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  by_cases ini : H.X.IsInit w
  · exact (H.ok.no_read_init rf ini s.write ha (not_init_own s.2)
      (by rintro rfl; exact r.not_write s.write) prior).elim
  rw [In,r.fp,sharedBytes.mem] at hl
  obtain ⟨_,_,rfl⟩ := hl
  obtain ⟨_,_,s'⟩ := writer P aligned K N hw ini hit
  exact (s'.unique s aligned hit ha) ▸ rf

end Lachesis.AllReduce.History
#print axioms Lachesis.AllReduce.History.static_safe
