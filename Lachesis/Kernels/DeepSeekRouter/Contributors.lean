import Kernels.DeepSeekRouter.Reset
import Kernels.DeepSeekRouter.Payload

/-! # Which writes enter a count

The word identity includes the CTA rank. A store to a different
table, even at the same byte offset, cannot enter its coherence order. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j k r p : Nat} {a b : H.E} {l : Location}
    {x : Access Location Empty .thread} {c : Region}
    (D : Watch H)

theorem on_word (ni : ¬H.X.IsInit a) (mem : H.X.IsMemOp a) (hit : H.X.In a l)
    (hl : l ∈ c.word r p) :
    ∃ t : S.Thread, ∃ ht : t.1.val = 1, ∃ i x,
      H.X.ev a = .own t (t,i) 0 (.acc x) ∧
      Memory t A.ℓ (D.view t ht).d (D.view t ht).s (D.view t ht).finish.j i x .shared := by
  have sp := Region.space H hl
  obtain ⟨t,i,k,x,ev,no,launch⟩ := H.payload ni mem hit (.inl (by rw [sp]; decide))
  have ht : t.1.val = 1 := by
    obtain ⟨_,_,rfl⟩ := Region.mem.mp hl
    simpa [Region.byte,eq_comm] using launch
  obtain ⟨rfl,h⟩ := D.memory ht ev no hit
  rw [sp] at h
  exact ⟨t,ht,i,x,ev,h⟩

def Added (r p : Nat) (a : H.E) : Prop :=
  ∃ t : S.Thread, ∃ ht : t.1.val = 1,
    slot t < 8*rows A.ℓ ∧ (D.view t ht).d.high.bits < 256 ∧
    rank t = r ∧ (D.view t ht).d.high.bits = p ∧
    H.X.ev a = .own t (t,76) 0 (.acc ⟨Region.hist.word r p,addOne (D.view t ht).d.prior⟩)

def Cleared (H : History g S A B) (r p : Nat) (a : H.E) : Prop :=
  ∃ t : S.Thread, t.1.val = 1 ∧ rank t = r ∧ tid t = p ∧
    H.X.ev a = .own t (t,41) 0 (.acc ⟨Region.hist.word r p,.write .weak 0⟩)

theorem writers (wr : H.X.Writes a) (ni : ¬H.X.IsInit a)
    (hl : l ∈ Region.hist.word r p) (hit : H.X.In a l) :
    Cleared H r p a ∨ D.Added r p a := by
  obtain ⟨t,ht,i,x,ev,h⟩ := D.on_word ni (.inr wr) hit hl
  cases h with
  | zero =>
    rw [In,Region.fp ev] at hit
    obtain ⟨_,rfl,rfl⟩ := Region.disjoint hit hl
    exact .inl ⟨t,ht,rfl,rfl,ev⟩
  | inc active valid =>
    rw [In,Region.fp ev] at hit
    obtain ⟨_,rfl,rfl⟩ := Region.disjoint hit hl
    exact .inr ⟨t,ht,active,valid,rfl,rfl,ev⟩
  | total | offset =>
    rw [In,Region.fp ev] at hit
    cases (Region.disjoint hit hl).1
  | _ => simp [Writes,acc?,ev,Op.writes] at wr

include D in
theorem reset_same (x : Cleared H r p a) (y : Cleared H r p b) : a = b := by
  obtain ⟨t,ht,rfl,rfl,ha⟩ := x
  obtain ⟨u,hu,hc,he,hb⟩ := y
  rw [← hc,← he] at hb
  exact D.unique_zero ht hu ha hb hc.symm he.symm

theorem reset_first (x : Cleared H r p a) (y : D.Added r p b) : H.X.Cause a b := by
  obtain ⟨t,ht,rfl,_,ha⟩ := x
  obtain ⟨u,hu,_,_,eq,_,hb⟩ := y
  exact D.zero_add ht hu eq.symm ha hb

theorem atomic (x : D.Added r p a) (y : D.Added r p b) : H.X.AtomicWith a b := by
  obtain ⟨_,_,_,_,_,_,ha⟩ := x
  obtain ⟨_,_,_,_,_,_,hb⟩ := y
  exact add_atomic ha hb

theorem reset_exists (pub : D.Published) (hr : r < 8) (hp : p < 256) :
    ∃ a, Cleared H r p a := by
  obtain ⟨t,⟨ht,hc,he⟩,_⟩ := H.thread (j:=1) (c:=r) (by decide) (by exact hr) hp
  let V := D.view t ht
  have lt : 41 < V.d.arrived t A.ℓ := by
    unfold Contribution.arrived Contribution.afterAtom
    split_ifs <;> decide
  have step : (D.path t).recd 41 = zero (S:=S) t :=
    (V.path.path.record (by simp [headEvents,cleared])).2.2
  obtain ⟨a,ha⟩ := (pub t ht).earlier lt (j:=0) (k:=0)
    (x:=.acc ⟨Region.hist.word (rank t) (tid t),.write .weak 0⟩)
    (by rw [ownAt,(D.path t).agree _ (lt.trans (pub t ht).lt),step]; rfl)
  exact ⟨a,t,ht,hc,he,by rwa [← hc,← he]⟩

end Lachesis.Router.Cluster.Watch
