import Kernels.SpeculativeTree.ReadSource
import Proofs.Kit.Safety

/-! # Ordering global accesses

All read and write footprints are subranges of a single word. Two
non-initial events on a shared byte of that word either belong to
different grids or are stores of its one owning lane. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls)
  {t u : S.Thread} {a : Tensor} {i j m z : Nat} {e f w : H.E} {l : Location}

def Readers : Prop :=
  ∀ {t : S.Thread} {e : H.E} {i k v ls},
    H.X.ev e = .own t (t,i) k (.acc ⟨ls,.read .weak .ret v⟩) →
    (∃ κ m b, (κ,Loc.heap m b) ∈ ls) → ReadView (calls (t.1.val/3)) t ls

def owner (x : Batch) (g : Nat) (a : Tensor) (i : Nat) : Nat × Nat :=
  if g%3 = 0 then (x.owner a i / 32,x.owner a i % 32)
  else if g%3 = 1 then (i%(x.size*x.chunks),0) else (i/x.nodes,0)

def Writers : Prop :=
  ∀ {t : S.Thread} {e : H.E} {q k op a i},
    H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) a.width,op⟩) →
    i < (calls (t.1.val/3)).length a → H.X.Writes e →
    (t.2.1.val,t.2.2.val) = owner (calls (t.1.val/3)) t.1.val a i ∧
      ∃ j v, H.Stored e t j a i v ∧ ∃ y, (H.runs t)[j]? = some ⟨[[y]],[]⟩

theorem after_grid {q k op}
    (prior : u.1.val < t.1.val) (own : H.X.thOf f = some u)
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) m,op⟩))
    (hi : i < (calls (t.1.val/3)).length a) (hp : 0 < m) (hm : m ≤ a.width)
    (kind : (∃ z, op = .write .weak z) ∨ (∃ z, op = .read .weak .ret z)) :
    H.X.Cause f e := by
  have plain : H.X.Plain e ∧ H.X.proxy e = .generic := by
    rcases kind with ⟨z,rfl⟩|⟨z,rfl⟩ <;> exact ⟨by simp [Exec.Plain,tcgen05,issueOf,he],proxy_own he⟩
  apply H.grid_cause prior own he _ plain.1 plain.2
  intro same
  exact past_array (by omega) he (Nat.mul_lt_mul_of_pos_left hi (hp.trans_le hm)) hp

theorem word_read (rd : H.Readers) (wr : H.Writers) (ready : H.Ready)
    (hr : H.X.Reads e) (hit : H.X.In e l) (hg : H.X.space l = .global) :
    ∃ t : S.Thread, ∃ q k v a i m, H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S)
      S.launches[t.1].ℓ (calls (t.1.val/3)) t a (a.width*i) m,.read .weak .ret v⟩) ∧
      i < (calls (t.1.val/3)).length a ∧ 0 < m ∧ m ≤ a.width ∧
      ¬CanWrite t.1.val a ∧ H.Filled t a i := by
  obtain ⟨u,i,k,⟨ls,op⟩,he,loc⟩ := H.global_access hr.not_init (.inl hr) hit hg
  have no : ¬H.X.Writes e := by
    intro hw
    obtain ⟨_,_,_,_,_,_,_,hi,h⟩ := H.writer hw hr.not_init ⟨_,hit,hg⟩
    obtain ⟨_,_,_,st,_⟩ := wr h hi hw
    unfold Stored at st
    simp [Reads,acc?,st,Op.reads] at hr
  obtain ⟨v,hv⟩ := H.weak_heap he loc hr no
  change op = _ at hv
  subst op
  obtain ⟨a,j,m,hi,hp,hm,rfl,sep,h⟩ := H.read_source ready he (rd he loc)
  exact ⟨_,_,_,_,_,_,_,he,hi,hp,hm,sep,h⟩
end Lachesis.SpeculativeTree.History
