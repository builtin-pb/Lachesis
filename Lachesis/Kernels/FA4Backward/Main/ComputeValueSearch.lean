import Kernels.FA4Backward.Main.TrafficCell

/-! # Locating the issuing instruction of an access to tensor memory

The candidate must start with a tensor issue. This test looks only at
the first event. It is independent of record truncation and, for a
store, of the number of attached words. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j k x p n m pc : Nat} {a : Act}
  {r : Record} {f g : List Act} {tag : Nat → Act → Prop}

def Trigger (r : Record) : Prop :=
  ∃ op : AsyncOp, (r.own[0]?).bind (·[0]?) = some (.issue op) ∧ op.tcgen05 ∧ op ≠ .commit

def Skip (t : S.Thread) (a : Act) := ∀ ⦃m r⦄, shape t a m r → ¬Trigger r

def Search (t : S.Thread) (tag : Nat → Act → Prop) (n : Nat) (f : List Act) :=
  ∀ ⦃j a m r⦄, f[j]? = some a → shape t a m r → Trigger r → tag (n+j) a

namespace Search

theorem join (left : Search t tag n f) (right : Search t tag (n+f.length) g) :
    Search t tag n (f++g) := by
  intro j a m r h hs target
  by_cases hit : j < f.length
  · rw [List.getElem?_append_left hit] at h
    exact left h hs target
  rw [List.getElem?_append_right (by omega)] at h
  rw [show n+j=n+f.length+(j-f.length) by omega]
  exact right h hs target

theorem cons (head : Skip t a ∨ tag n a) (tail : Search t tag (n+1) g) :
    Search t tag n (a::g) := by
  intro j y m r h hs target
  cases j with
  | zero =>
    cases h
    exact head.resolve_left fun no => no hs target
  | succ j =>
    rw [show n+j.succ = n+1+j by omega]
    exact tail h hs target

theorem plain (h : ∀ y ∈ g, Skip t y) : Search t tag n g := by
  intro j y m r h' hs target
  exact (h y (List.mem_of_getElem? h') hs target).elim

theorem empty : Search t tag n [] := plain (by simp)

theorem loop {b : Load.Book}
    (turn : ∀ i < k, Search t tag (b.baseAt i) (b.turn i)) :
    Search t tag b.pre.length (b.page k) := by
  induction k with
  | zero => exact empty
  | succ k ih =>
    have eq : b.page (k+1) = b.page k ++ b.turn k := by
      rw [Load.Book.page,List.range'_concat,List.flatMap_append,List.flatMap_singleton,
        zero_add,one_mul]
      rfl
    rw [eq]
    exact join (ih fun i hi => turn i (by omega)) (turn k (by omega))

end Search

namespace Skip

theorem append (hl : ∀ a ∈ g, Skip t a) (hr : ∀ a ∈ f, Skip t a) :
    ∀ a ∈ g++f, Skip t a :=
  fun a ha => (List.mem_append.mp ha).elim (hl a) (hr a)

theorem cons (ha : Skip t a) (hr : ∀ b ∈ g, Skip t b) :
    ∀ b ∈ a::g, Skip t b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact ha
  exact hr _ hb

theorem one (h : Skip t a) : ∀ b ∈ [a], Skip t b :=
  cons h (by simp)

theorem optional {q : Prop} [Decidable q] (h : ∀ a ∈ g, Skip t a) :
    ∀ a ∈ gate q g, Skip t a := by
  unfold gate
  split
  · exact h
  simp

theorem synced {u : Told} {ord test : Bool} {rest : List (List (Ev Place))} :
    ¬Trigger (sync t m pc x ord u rest test) := by
  rintro ⟨op,eq,_⟩
  rw [sync_head] at eq
  cases eq

theorem elect : Skip t (Main.elect t pc) := by
  rintro _ _ ⟨⟨u,rfl⟩,_⟩
  exact synced

theorem chosen (h : ∀ a ∈ g, Skip t a) :
    ∀ a ∈ picked D t pc g, Skip t a :=
  cons elect (optional h)

theorem normal (h : ¬Trigger r) : Skip t (fixed r) := by
  rintro _ _ ⟨rfl,_⟩
  exact h

theorem broadcast : Skip t (.broadcast pc x) := by
  rintro _ _ ⟨u,rfl⟩ ⟨_,eq,_⟩
  rw [shuffle_head] at eq
  cases eq

theorem fence {f} : Skip t (fixed ⟨[[.fence f]],[]⟩) :=
  normal (by simp [Trigger])

theorem bar {bid w} : Skip t (.barrier t pc bid k w) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  exact synced

theorem poll {fp sc odd rd} : Skip t (.poll fp sc odd rd) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  simp [Trigger,pollRecord]

theorem signal {fp sc wr b} : Skip t (.signal fp sc wr b) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  simp [Trigger,signalRecord]

theorem report : Skip t (.commitBoth t p) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  simp [Trigger,reported]

theorem tcWait {w} : Skip t (.tcWait t pc w) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  exact synced

theorem warpBarrier : Skip t (.warpBarrier t pc) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  exact synced

theorem exit : Skip t (fixed exitRecord) :=
  normal (by simp [Trigger,exitRecord])

theorem commit : Skip t (fixed Reduce.commit) :=
  normal (by simp [Trigger,Reduce.commit])

theorem wait : Skip t (fixed (Reduce.wait k)) :=
  normal (by simp [Trigger,Reduce.wait])

theorem store4 : Skip t (.store4 t p) := by
  rintro _ _ ⟨⟨⟨ws,_⟩,rfl⟩,_⟩ ⟨_,eq,_⟩
  cases ws <;> cases eq

theorem stats {dot g} : Skip t (Compute.Stats.action t dot g j) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩ ⟨_,eq,_⟩
  cases dot <;> cases eq

theorem reduce : Skip t (.cpReduce D t p x k) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩ ⟨op,eq,tc,_⟩
  cases eq
  cases tc

theorem tile {z : Tile} : Skip t (.tile D t z p x) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩ ⟨op,eq,tc,_⟩
  cases eq
  cases tc

theorem bulk {z : Buffer} : Skip t (Load.bulk D t z i p x) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩ ⟨op,eq,tc,_⟩
  cases eq
  cases tc

theorem peer : Skip t (Compute.copy t) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩ ⟨op,eq,tc,_⟩
  cases eq
  cases tc

end Skip
end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Search.loop
#print axioms Lachesis.Backward.Main.Tensor.Skip.tile
