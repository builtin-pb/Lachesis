import Kernels.FA4SplitContext.W15Inspect

/-! # A visible operation determines the round and position -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Exec
open Dispatch (Record Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k h n x : Nat} {r : Record}
  {e w : H.E} {y z : Ev Location} {d : Packet} {odd : Bool}

def Checked (H : History c S p f a) (t : S.Thread) :=
  ∀ ⦃i k y e r⦄, H.X.ev e = .own t (t,i) k y →
    (H.runs t)[i]? = some r → ¬ Tile.Seed.Quiet r → Legal H t i r

theorem occurs (ev : H.X.ev e = .own t (t,i) k y) :
    ∃ r : Record, (H.runs t)[i]? = some r ∧ y ∈ r.own.flatten := by
  obtain ⟨_,_,eq,at_⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨_,st,last⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨r,hr,List.mem_flatten.mpr ⟨_,List.mem_of_getElem? st,List.mem_of_getElem? last⟩⟩

theorem observed {fp : List Location} {op : Op Empty .thread} {l : Location}
    (hit : l ∈ fp) (where_ : l ∈ Tile.shared x 2384 16 ∨ l ∈ Tile.shared x 2368 8 ∨
      l ∈ Tile.shared x 2376 8)
    (mem : Ev.acc ⟨fp,op⟩ ∈ r.own.flatten) : ¬Tile.Seed.Quiet r := by
  intro quiet
  obtain ⟨_,hst,he⟩ := List.mem_flatten.mp mem
  have h := quiet.2 _ hst _ he l hit
  rcases where_ with h'|h'|h'
  all_goals
    obtain ⟨_,_,rfl⟩ := shared_byte h'
    simp at h

theorem prior (R : Ready H t i n h) (hr : (H.runs t)[i]? = some r)
    (tag : Check.tag r = h) :
    Ready H t i (ord H t i) h ∧ stage H t i = h :=
  ⟨by rw [R.count]; exact R,(phase R.start hr).trans tag⟩

theorem distinct {x : Nat} : Tile.shared x 2376 8 ≠ Tile.shared x 2368 8 := by
  intro bad
  have eq := congrArg number bad
  change 2376 = 2368 at eq
  contradiction

theorem here {off n : Nat} (pos : 0 < n) :
    (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) off) ∈ Tile.shared x off n :=
  List.mem_map.mpr ⟨0,List.mem_range.mpr pos,rfl⟩

def Position (H : History c S p f a) (t : S.Thread) (i h : Nat) :=
  Ready H t i (ord H t i) h ∧ stage H t i = h

theorem Position.same (a : Position H t i h) (b : Position H t j h)
    (fit : h < 6) (same : ord H t i = ord H t j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · have bad := b.1.prior i lt (by rw [a.2]; exact fit)
    rw [a.2,same] at bad
    exact (Nat.lt_irrefl _ bad).elim
  · exact eq
  have bad := a.1.prior j gt (by rw [b.2]; exact fit)
  rw [b.2,same] at bad
  exact (Nat.lt_irrefl _ bad).elim

theorem one_at {l : List (Ev Location)}
    (hr : (H.runs t)[i]? = some ⟨[l,[y]],[]⟩)
    (ev : H.X.ev e = .own t (t,i) 1 z) {v}
    (hw : H.X.ev w = .own t (t,i) 1 v) : e = w := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {u s} (raw : H.X.ev u = .own t (t,i) 1 s) : name u = .own t i 1 0 := by
    obtain ⟨q,b,eq,tag,ho⟩ := Prog.own_name hn raw
    obtain rfl : i = q := (Prod.mk.inj eq).2
    cases b <;> simp [ownAt,hr] at ho
    exact tag
  exact inj ((one ev).trans (one hw).symm)

variable (C : Checked H t)
include C

theorem heard (h : Hearing H t i odd e) :
    Position H t i 3 ∧ odd = ((ord H t i + 1)%2 == 0) ∧
      ∃ l y, (H.runs t)[i]? = some ⟨[l,[y]],[]⟩ := by
  obtain ⟨v,ev⟩ := h
  obtain ⟨r,hr,mem⟩ := occurs ev
  have law := C ev hr (observed (here (by decide)) (.inr (.inl (here (by decide)))) mem)
  cases law with
  | other free => exact Bool.false_ne_true (free _ mem) |>.elim
  | take count sh | hear count sh =>
    obtain ⟨_,_,rfl⟩ := sh
    simp [distinct,Ne.symm distinct] at mem
    all_goals
      exact ⟨prior count hr rfl,by rw [count.count]; exact mem.1,_,_,hr⟩
  | tell _ _ sh | give _ sh => obtain ⟨_,rfl⟩ := sh; simp at mem
  | store _ _ _ eq => subst r; simp [Packet.stores] at mem

theorem taken (h : Taking H t i odd e) :
    Position H t i 0 ∧ odd = (ord H t i % 2 == 0) ∧
      ∃ l y, (H.runs t)[i]? = some ⟨[l,[y]],[]⟩ := by
  obtain ⟨v,ev⟩ := h
  obtain ⟨r,hr,mem⟩ := occurs ev
  have law := C ev hr (observed (here (by decide)) (.inr (.inr (here (by decide)))) mem)
  cases law with
  | other free => exact Bool.false_ne_true (free _ mem) |>.elim
  | take count sh | hear count sh =>
    obtain ⟨_,_,rfl⟩ := sh
    simp [distinct,Ne.symm distinct] at mem
    all_goals
      exact ⟨prior count hr rfl,by rw [count.count]; exact mem.1,_,_,hr⟩
  | tell _ _ sh | give _ sh => obtain ⟨_,rfl⟩ := sh; simp at mem
  | store _ _ _ eq => subst r; simp [Packet.stores] at mem

end Lachesis.FA4SplitContext.W15.Check
