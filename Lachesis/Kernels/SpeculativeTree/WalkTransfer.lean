import Kernels.SpeculativeTree.Transfer
import Kernels.SpeculativeTree.WalkWord

/-! # Only the walk lane for this request can supply these words -/
namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t u : S.Thread} {a : Tensor} {i j m z : Nat}
  {v : Val} {e f w : H.E}

theorem Stored.index {b l k q op}
    (hw : H.Stored e t j b l z)
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) a.width,op⟩))
    (hl : l < (calls (t.1.val/3)).length b) (hi : i < (calls (t.1.val/3)).length a) :
    b = a ∧ l = i := by
  have same := Access.mk.inj (Ev.acc.inj (Event.own.inj (hw.symm.trans he)).2.2.2)
  have eq := H.read_inj (t:=t) (y:=.num 0) (z:=.num 0) hl hi
    (by simp only [wordRead,same.1])
  exact ⟨eq.1,eq.2.1⟩

theorem walk_overlap {q k}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) m,.read .weak .ret v⟩))
    (hi : i < (calls (t.1.val/3)).length a) (hm : m ≤ a.width)
    (ha : a = .metadata ∨ a = .draft)
    (hw : H.X.Writes f) (ni : ¬H.X.IsInit f) (ov : H.X.Overlap e f) :
    ∃ (u : S.Thread) (j v : Nat), H.Stored f u j a i v ∧ u.1.val%3 = 0 ∧
      (t.1.val/3 = u.1.val/3 ∨ a = .metadata) ∧
      let x := calls (u.1.val/3)
      request u < x.size ∧ x.owner a i = request u ∧ (a,i,v) ∈ walkWrites x (request u) := by
  obtain ⟨u,q',k',op,can,hi',same,hf⟩ := H.overlap_word he hi hm hw ni ov
  have g : u.1.val%3 = 0 := by
    rcases ha with rfl|rfl <;> simpa [CanWrite] using can
  have s : t.1.val/3 = u.1.val/3 ∨ a = .metadata := by
    rcases ha with rfl|rfl <;> simp_all only [List.mem_cons,List.not_mem_nil,reduceCtorEq,or_false,or_true]
  have wr : op.writes := by simpa [Exec.Writes,acc?,hf,Warp.writes_mapR] using hw
  obtain ⟨hu,j,b,l,y,ok,h⟩ := H.walk_stored g hf wr
  obtain ⟨hl,owner⟩ := walk_word (H.inputs u.1) hu ok
  obtain ⟨rfl,rfl⟩ := Stored.index H h hf hl hi'
  exact ⟨_,_,_,h,g,s,hu,owner,ok⟩

theorem walk_read {q k} (ht : t.1.val%3 ≠ 0)
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) m,.read .weak .ret v⟩))
    (hi : i < (calls (t.1.val/3)).length a) (hp : 0 < m) (hm : m ≤ a.width)
    (ha : a = .metadata ∨ a = .draft) (hz : z < 256^m) {b : Nat}
    (hb : b < (calls (t.1.val/3)).size)
    (ok : ∀ y, (a,i,y) ∈ walkWrites (calls (t.1.val/3)) b ↔ y = z) :
    v = .num z := by
  let x := calls (t.1.val/3)
  have member := (ok z).mpr rfl
  have owner := (walk_word (H.inputs t.1) hb member).2
  obtain ⟨u,g,req⟩ := H.walk_lane (H.stream.index t.1.isLt) hb
  have same : t.1.val/3 = u.1.val/3 := by omega
  have early : u.1.val < t.1.val := by omega
  have ug : u.1.val%3 = 0 := by omega
  have past := past_array (H:=H) ht he (Nat.mul_lt_mul_of_pos_left hi (hp.trans_le hm)) hp
  obtain ⟨_,_,d,ex⟩ := H.grid_exit early he (by simp) (fun _ => past)
  have issued := H.walk_issued ug ex (by rw [req,←same]; exact hb)
    (a:=a) (i:=i) (v:=z) (by rw [req,←same]; exact member)
  obtain ⟨f,posted⟩ := latest issued (fun _ _ h => h.walk_record ug)
  apply transfer he hi hp hm hz early same posted
  intro y hy ni ov
  obtain ⟨r,j,c,write,rg,_,_,rn,hm⟩ := H.walk_overlap he hi hm ha hy ni ov
  refine ⟨r,j,c,write,?_⟩
  intro eq
  rw [← eq] at rn hm
  have req' : request r = b := rn.symm.trans owner
  rw [req'] at hm
  exact ⟨H.walk_ext rg ug (eq.symm.trans same) (req'.trans req.symm),(ok c).mp hm⟩
end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.walk_read
