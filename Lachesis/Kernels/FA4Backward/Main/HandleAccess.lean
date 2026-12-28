import Kernels.FA4Backward.Main.HandleClass
import Kernels.FA4Backward.Main.HandleRecords
import Kernels.FA4Backward.Private
import Proofs.Kit.Launches

/-! # Every event at a protected address has a synchronous origin -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Exec

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {i j k c : Nat} {w : Bool} {r : Record} {l : Place}
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {a : H.E}

private theorem no_unit (ok : H.Sound) (h : Active D t)
    (hr : (H.runs t)[i]? = some r) (pe : H.Present t i) (p : Protected l) :
    ∀ us ∈ r.unit, ∀ x ∈ us, l ∉ x.fp := by
  rcases possible ok h hr pe with clean|⟨_,g⟩|cut|⟨_,_,_,b,_⟩
  · exact fun us hu x hx hl => clean.2 _ hu _ hx _ hl p
  · rw [alloc_unit g]; simp
  · obtain ⟨v,hv⟩ := cut.read
    rw [Option.some.inj (hr.symm.trans hv)]
    simp [handleRead]
  rw [bar_unit b]; simp

private theorem source (D : Setup S) (ok : H.Sound) (p : Protected l)
    (hl : H.X.In a l) (ni : ¬H.X.IsInit a) :
    ∃ t : S.Thread, Active D t ∧ ∃ i k y r st,
      H.X.ev a = .own t (t,i) k y ∧ (H.runs t)[i]? = some r ∧
      st ∈ r.own ∧ y ∈ st ∧ l ∈ y.fp := by
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone l := by
    obtain ⟨c,mem|rfl|rfl⟩ := p
    · obtain ⟨j,_,rfl⟩ := mem_sharedBytes.mp mem
      unfold FA4Causal.sm
      infer_instance
    · unfold Alloc.hand
      infer_instance
    unfold gate
    infer_instance
  have id : ∃ x, l = (some 1,x) := by
    obtain ⟨c,mem|rfl|rfl⟩ := p
    · obtain ⟨j,_,rfl⟩ := mem_sharedBytes.mp mem
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨x,rfl⟩ := id
  obtain ⟨t,ht,i,k,j,y,ev,atY,mem⟩ := H.local_event
    (fun u hu _ _ hr pe => no_unit ok (D:=D) ⟨hu⟩ hr pe p) hl ni
  simp only [ownAt,Option.bind_eq_some_iff] at atY
  obtain ⟨r,hr,st,hs,hy⟩ := atY
  exact ⟨t,⟨ht⟩,i,k,y,r,st,ev,hr,List.mem_of_getElem? hs,List.mem_of_getElem? hy,mem⟩

theorem gates (D : Setup S) (ok : H.Sound)
    (hl : H.X.In a (gate c)) (ni : ¬H.X.IsInit a) :
    ∃ t : S.Thread, ∃ i k y w, H.X.ev a = .own t (t,i) k y ∧
      tid t < 416 ∧ Visit H t i w := by
  have p : Protected (gate c) := ⟨c,.inr (.inr rfl)⟩
  obtain ⟨t,h,i,k,y,r,st,ev,hr,hs,he,hit⟩ := source D ok p hl ni
  rcases possible ok h hr ⟨_,_,_,ev⟩ with clean|⟨_,g⟩|cut|⟨pc,m,w,b,ht,_⟩
  · exact (clean.1 _ hs _ he _ hit p).elim
  · exact (alloc_gate g hs he c hit).elim
  · obtain ⟨v,hv⟩ := cut.read
    rw [Option.some.inj (hr.symm.trans hv)] at hs
    exact (handle_gate hs he c hit).elim
  exact ⟨t,i,k,y,w,ev,ht,pc,m,r,hr,b,bar_pass b hs he hit p⟩

theorem writes (D : Setup S) (ok : H.Sound) (loc : l ∈ sharedBytes c 288 4 ∨ l = Alloc.hand c)
    (hl : H.X.In a l) (ni : ¬H.X.IsInit a) (hw : H.X.Writes a) :
    ∃ t : S.Thread, ∃ i k y, H.X.ev a = .own t (t,i) k y ∧ Grant H t i := by
  have p : Protected l := ⟨c,loc.imp_right Or.inl⟩
  obtain ⟨t,h,i,k,y,r,st,ev,hr,hs,he,hit⟩ := source D ok p hl ni
  rcases possible ok h hr ⟨_,_,_,ev⟩ with clean|⟨m,g⟩|cut|⟨pc,m,w,b,_⟩
  · exact (clean.1 _ hs _ he _ hit p).elim
  · exact ⟨t,i,k,y,ev,m,r,hr,g,alloc_pass g hs he hit p⟩
  · obtain ⟨v,hv⟩ := cut.read
    rw [Option.some.inj (hr.symm.trans hv)] at hs
    rw [handle_own hs he] at ev
    simp only [Writes,acc?,ev] at hw
    cases hw
  exact (bar_handle h b hs he loc hit).elim

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.gates
#print axioms Lachesis.Backward.Main.Handle.writes
