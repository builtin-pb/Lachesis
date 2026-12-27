import Kernels.AllReduce.Slot.Push
import Kernels.AllReduce.Slot.Source
import Kernels.AllReduce.Norm.LoadSum

/-! # Classification from an issued action in either text -/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
  {A : H.Control} {i : Nat} {rc : Record}

namespace Push.Plan

def Outside (κ : Nat) (r : Record) : Prop :=
  apartSlots κ r ∧ ∀ st ∈ r.own, ∀ x ∈ st, x ≠ .fail ∧ ∀ a, x = .acc a → a.op.blocks = false

private theorem Outside.param {κ o n : Nat} {p : Fin S.launches.length} {v : Val} :
    Outside κ (argumentRead (S := S) p o n v) := by
  exact ⟨apartSlots.param,by simp [argumentRead,Op.blocks]⟩

private theorem Outside.read {κ : Nat} {ls : List (List Location)} {v : Told}
    (h : ∀ l ∈ ls, offSlots κ l) : Outside κ (readVec ls .weak v) := by
  refine ⟨apartSlots.read h,?_⟩
  intro st hs x hx
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,d⟩,_,rfl⟩ := List.mem_map.mp hx
  simp [Op.blocks]

theorem outside {P : H.Prefix t} {j r n x y u : Nat} (K : Plan P j r n x y u)
    (mem : (i,rc) ∈ before (S:=S) t.1 C j r x y u K.w K.v K.z K.first ++ K.clr ++
      K.sums ++ K.clr' ++ [(K.last,⟨[[.exit]],[]⟩)])
    (other : (i,rc) ∉ K.payload) : Outside t.1.val rc := by
  simp only [payload,List.mem_append,not_or] at other
  simp only [before,List.mem_append] at mem
  rcases mem with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
  · unfold admission at h
    split at h <;> simp at h
    obtain ⟨_,rfl⟩ := h
    simp [Outside,apartSlots]
  · simp only [Push.grid,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact Outside.param
    · simp [Outside,apartSlots]
  · unfold release at h
    split at h <;> simp at h
    obtain ⟨_,rfl⟩ := h
    simp [Outside,apartSlots]
  · simp only [turnReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
      first | exact Outside.param | exact Outside.read (offSlots.heapVec (by decide) (by decide))
  · simp only [shardReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
      first | exact Outside.param | exact Outside.read (offSlots.heapVec (by decide) (by decide))
  · exact (other.1.1.1 h).elim
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    simp [Outside,apartSlots]
  · exact (other.1.1.2 h).elim
  · exact (other.1.2 h).elim
  · exact (other.2 h).elim
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    simp [Outside,apartSlots]

end Push.Plan

namespace History.Buffers
variable (B : Buffers A)

theorem norm_locations (hn : 8 ≤ t.1.val%16)
    (first : ∀ i < 4, (A.first t).get i =
      (words (C.prior (t.1.val/16))).getD i 0 % 2^32) :
    Poll.Located (S.prog.env t) 1 (fun _ => Norm.ptr C (t.1.val%8) t.2.1.val t.2.2.val (A.first t))
      (sums (S:=S) C t) := by
  obtain ⟨turn,size⟩ := Control.turn_size H
    (List.getElem?_eq_some_iff.mp (H.contract.row_at t.1)).1 first
  obtain ⟨hx,hu⟩ := H.norm_dims t hn
  have hi := hx.trans_le (H.contract.rows _ (List.mem_of_getElem? (H.contract.row_at t.1))).2
  have hr : t.1.val%8 < 8 := by omega
  rw [Norm.ptr_eq H (H.contract.call t.1) hr hi hu turn size]
  exact Push.norm_located H (H.contract.call t.1) hr hi hu

theorem only_norm (hn : 8 ≤ t.1.val%16)
    (live : ∃ y k x, H.X.ev y = .own t (t,i) k x)
    (mem : (i,rc) ∈ (B.norm t hn).out) : B.Only t i rc := by
  obtain ⟨e,k,x,ev⟩ := live
  have lo := ((B.norm t hn).path.record mem).1
  have first := A.norm_values hn ev ((B.norm t hn).later.trans_le lo)
  have act := (B.norm t hn).result.actions (norm_locations hn first) _ _ mem
  refine B.read (off:=fun _ w => C.sumSlot (t.1.val/16) t.2.1.val t.2.2.val + 4*w)
    (r:=t.1.val%8) (by omega) (fun _ => by omega) act ?_
  intro _ _ w hw
  obtain ⟨hx,hu⟩ := H.norm_dims t hn
  have eq : AllReduce.norm (t.1.val/16) (t.1.val%8) = t.1.val := by unfold AllReduce.norm; omega
  exact ⟨t.2.1.val%8,14+t.1.val%8,Eq.mp (congrArg (Route C (t.1.val/16) (t.1.val%8)
    (C.sumSlot (t.1.val/16) t.2.1.val t.2.2.val + 4*w) (t.2.1.val%8) (14+t.1.val%8)) eq)
    (Route.sum hx hu hw rfl)⟩

theorem classify (live : ∃ y k x, H.X.ev y = .own t (t,i) k x) :
    apartSlots t.1.val ((A.path t).recd i) ∨ B.Only t i ((A.path t).recd i) := by
  obtain ⟨e,k,x,ev⟩ := live
  have here := (A.path t).seen (A.aligned t) ev
  rcases lt_or_ge (t.1.val%16) 8 with hp|hn
  · have mem := ((A.path t).observed (A.aligned t) ev (B.plan t hp).walk).1
    by_cases active : (i,(A.path t).recd i) ∈ (B.plan t hp).payload
    · exact .inr (B.only_push hp ⟨e,k,x,ev⟩ active)
    · exact .inl ((B.plan t hp).outside mem active).1
  · by_cases active : (B.norm t hn).lo ≤ i ∧ i < (B.norm t hn).hi
    · have mem := ((A.path t).record (A.aligned t) ev (B.norm t hn).path active.1 active.2).1
      exact .inr (B.only_norm hn ⟨e,k,x,ev⟩ mem)
    exact .inl ((B.norm t hn).other _ here (by omega))

end History.Buffers
end Lachesis.AllReduce
