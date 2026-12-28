import Kernels.FA4Backward.Main.InternalBasic
import Kernels.FA4Backward.Main.LoadReadOff

/-! # Objects in the shared header

Check both the location and operation. A parity query or an mbarrier
update must name a whole permitted word. No other operand of an action
after initialization may name a byte of the header (except the handle).
Use the same test with floor zero to exclude particular words by opcode
alone, even when we have no information about the data addresses. -/

namespace Lachesis.Backward.Main.Port
open Front Setup Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option Elab.async false

def tag {R a} : Op R a → Option Bool
  | .fresh _ => some false
  | .rmw _ (.mb ..) .. | .rmw _ .mbInc .. => some true
  | .read _ (.test (.parity _)) _ | .read _ (.wait (.parity _)) _ => some true
  | _ => none

@[simp] theorem rename {R R' a} (op : Op R a) (f : R → R') :
    tag (op.mapR f) = tag op := by
  cases op with
  | read _ u _ => cases u with
    | test c | wait c => cases c <;> rfl
    | _ => rfl
  | rmw _ u _ _ => cases u <;> rfl
  | _ => rfl

def clear (lo : Nat) (l : Place) : Prop :=
  match l.2 with
  | .byte _ (some (_, none)) o => lo ≤ o ∨ (288 ≤ o ∧ o < 292)
  | _ => True

def check (ps : Nat → Prop) (lo : Nat) (k : Option Bool) (fp : List Place) : Prop :=
  match k with
  | some true => ∃ c p, ps p ∧ fp = sharedBytes c p 8
  | some false => False
  | none => ∀ l ∈ fp, clear lo l

def own (e : Ev Place) := match e with | .acc a => tag a.op | _ => none

def Good (ps : Nat → Prop) (lo : Nat) (r : Record) : Prop :=
  (∀ st ∈ r.own, ∀ e ∈ st, check ps lo (own e) e.fp) ∧
  (∀ st ∈ r.unit, ∀ b ∈ st, check ps lo (tag b.op) b.fp)

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record}
  {pc m x p n c k lo : Nat} {w : Bool} {u : Told} {ps : Nat → Prop}

theorem free {l : Place} : clear 0 l := by
  unfold clear
  split <;> simp

theorem shared (h : lo ≤ p) : ∀ l ∈ sharedBytes c p n, clear lo l := by
  intro l hl
  obtain ⟨j,_,rfl⟩ := mem_sharedBytes.mp hl
  simp [FA4Causal.sm_eq,clear]
  omega

theorem handle : ∀ l ∈ sharedBytes c 288 4, clear lo l := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := mem_sharedBytes.mp hl
  simp [FA4Causal.sm_eq,clear]
  omega

theorem barrier (h : ps p) : check ps lo (some true) (sharedBytes c p 8) :=
  ⟨c,p,h,rfl⟩

theorem meeting (t : S.Thread) (m : Nat) : clear lo ((S.prog.env t).meet full m) := by
  rw [shuffle_slot]; trivial

theorem meet_place (t : S.Thread) (m : Nat) :
    ∀ a b, (a,b) = (S.prog.env t).meet full m → clear lo (a,b) := by
  intro a b eq
  rw [eq]
  exact meeting t m

theorem synced {ord test : Bool} {rest : List (List (Ev Place))}
    (h : ∀ st ∈ rest, ∀ e ∈ st, check ps lo (own e) e.fp) :
    Good ps lo (sync t m pc x ord u rest test) := by
  unfold sync
  dsimp only
  split
  · refine ⟨?_,by simp⟩
    intro st hs
    rcases List.mem_append.mp hs with hs | hs
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp [Ev.fp,own,tag,check,meetEv] <;> exact meet_place t m
    exact h st hs
  simp [Good,meetEv,Ev.fp,own,tag,check]
  exact meet_place t m

theorem shuffled {lane : Fin 32} : Good ps lo (shuffleRecord t m pc x lane u) := by
  unfold shuffleRecord
  dsimp only
  split
  · split <;> simp [Good,StepOut.fail,syncEvs,meetEv,Ev.fp,own,tag,check] <;> exact meet_place t m
  simp [Good,StepOut.fail,meetEv,Ev.fp,own,tag,check]
  exact meet_place t m

theorem counted_bar {bid : BarId} (h : shape t (.barrier t pc bid k w) m r) : Good ps lo r := by
  obtain ⟨⟨u,rfl⟩,_⟩ := h
  apply synced
  cases w <;> simp [counted,barEvs,own,tag,check,Ev.fp,bar_slot,clear]

theorem take (h : shape t (.alloc t) m r) : Good ps lo r := by
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := h
  apply synced
  unfold Alloc.grant
  dsimp only
  split_ifs <;> simp [Ev.fp,own,tag,check,shuffle_slot,Alloc.word,Alloc.hand,clear,
    Alloc.mem_cells] <;>
    repeat' first | apply And.intro | exact True.intro | exact fun a b e => handle (lo:=lo) (a,b) e | grind

theorem stop (h : shape t (.relinquish t) m r) : Good ps lo r := by
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := h
  apply synced
  unfold Alloc.giveUp
  dsimp only
  split_ifs <;> simp [Ev.fp,own,tag,check,Alloc.word,clear]

theorem give (h : shape t (.dealloc t) m r) : Good ps lo r := by
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := h
  apply synced
  unfold Alloc.free
  dsimp only
  split_ifs <;> simp [Ev.fp,own,tag,check,Alloc.word,clear,Alloc.mem_cells]

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.take
