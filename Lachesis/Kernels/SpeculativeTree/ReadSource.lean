import Kernels.SpeculativeTree.ReadView

/-! # The source of an observed read exists even if other grids have not finished -/

namespace Lachesis.SpeculativeTree.History
open Front Exec Chunk CoarseStage
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    {t : S.Thread} (H : History S programs n calls)
    {e : H.E} {v : Val} {ls : List Location} {q : S.Thread × Nat} {k : Nat}

def Filled (H : History S programs n calls) (t : S.Thread) (a : Tensor) (i : Nat) : Prop :=
  (∃ z, S.launches[t.1].ℓ.Holds ((calls (t.1.val/3)).addr a i) a.width z) ∨
  ∃ u : S.Thread, ∃ w j z, H.Stored w u j a i z ∧ u.1.val < t.1.val ∧ u.1.val/3 = t.1.val/3

theorem read_source (ready : H.Ready)
    (he : H.X.ev e = .own t q k (.acc ⟨ls,.read .weak .ret v⟩))
    (h : ReadView (calls (t.1.val/3)) t ls) :
    ∃ a i m, i < (calls (t.1.val/3)).length a ∧ 0 < m ∧ m ≤ a.width ∧
      ls = arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a (a.width*i) m ∧
      ¬CanWrite t.1.val a ∧ H.Filled t a i := by
  let x := calls (t.1.val/3)
  have hx := H.inputs t.1
  cases h with
  | @input a i z hi hv sep =>
    exact ⟨a,i,_,hi,by cases a <;> decide,le_rfl,rfl,sep,.inl ⟨z,hv⟩⟩
  | @metadata b j m ht hb hj hm =>
    have bound : 3*b+j < x.length .metadata := by
      have := hx.sizes.2.1; change _ < 3*1024; omega
    have hpos : 0 < m := by omega
    have p : 8*(3*b+j) < x.bytes .metadata :=
      Nat.mul_lt_mul_of_pos_left bound (by decide : 0 < Tensor.metadata.width)
    have past := past_array (H:=H) ht he p hpos
    obtain ⟨u,g,req⟩ := H.walk_lane (H.stream.index t.1.isLt) hb
    have lt : u.1.val < t.1.val := by omega
    have eq : u.1.val/3 = t.1.val/3 := by omega
    obtain ⟨_,_,d,ex⟩ := H.grid_exit lt he (by simp) (fun _ => past)
    have mem : (Tensor.metadata,3*b+j,metaValue x b j) ∈ walkWrites x b :=
      (walk_metadata hj).mpr rfl
    obtain ⟨w,j',hw⟩ := H.walk_issued (t:=u) (by omega) ex (by rw [req,eq]; exact hb)
      (a:=.metadata) (i:=3*b+j) (v:=metaValue x b j) (by rw [req,eq]; exact mem)
    exact ⟨.metadata,_,m,bound,hpos,by change m ≤ 8; omega,rfl,
      by simp [CanWrite,ht],.inr ⟨u,w,j',_,hw,lt,eq⟩⟩
  | @plane b c s ht hb hc hs =>
    let a : Tensor := if s < 2 then .sums else .valid
    let i := slot x b s c
    have hw : a.width = 4 := by unfold a; split <;> rfl
    have bound : i < x.length a := plane_bound hx hb hc hs
    have bl : 4*i+4 ≤ x.bytes a := by
      rw [←Nat.mul_succ,Batch.bytes,hw]; exact Nat.mul_le_mul_left _ bound
    obtain ⟨u,g,cta,lane⟩ := H.chunk_lane (H.stream.index t.1.isLt) hb hc
    have same : u.1.val/3 = t.1.val/3 := by omega
    have early : u.1.val < t.1.val := by omega
    have gu : u.1.val%3 = 1 := by omega
    have past := past_array (H:=H) (by omega) he (by omega : 4*i < x.bytes a) (by decide)
    obtain ⟨_,_,d,ex⟩ := H.grid_exit early he (by simp) (fun _ => past)
    obtain ⟨w,put⟩ := issued_global (Chunk.ready H.transfers ready _) gu lane ex s hs
    obtain ⟨oi,ov⟩ := plane_value cta hc s
    rw [same,oi,ov] at put
    exact ⟨a,i,4,bound,by decide,hw.ge,by rw [hw],
      by unfold a; split <;> simp [CanWrite,ht],.inr ⟨u,w,_,_,put,early,same⟩⟩

end Lachesis.SpeculativeTree.History
