import Kernels.FA4SplitContext.MatrixPublication
import Kernels.FA4SplitContext.MatrixRecorded
import Kernels.FA4SplitContext.PrepareAnswer
import Kernels.FA4SplitContext.FBarClear

/-! # The allocator is disjoint from all addressable windows -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Room
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {u : Told} {v : Pick} {x i j k m n d pc : Nat}
  {r : Record} {op : Instr Reg}
open Warp
variable {a' : Option Location}

def word (x : Nat) : Location := (some 1,.alloc x 1)

def Clear (x : Nat) (r : Record) :=
  (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → word x ∉ a.fp) ∧
    (∀ us ∈ r.unit, ∀ a ∈ us, word x ∉ a.fp)

theorem Clear.fail (clean : Clear x r) : Clear x r.fail := by
  refine ⟨?_,clean.2⟩
  intro st hs b hb
  rcases List.mem_append.mp hs with used|fail
  · exact clean.1 _ used _ hb
  obtain rfl := List.mem_singleton.mp fail
  simp at hb

private def set (e : Env Reg Location) (a : Option Location) := {e with alloc := a}

private theorem separate {wr : Bool}
    (other : a' ≠ some (word x)) (h : Placed (set (S.prog.env t) a') op wr (word x)) : False := by
  rcases h with ⟨_,_,_,loc,_⟩|⟨_,bar⟩|⟨idx,round⟩|alloc|wg
  · simp only [set,History.locate] at loc
    obtain ⟨l,hl,h⟩ := Option.map_eq_some_iff.mp loc
    obtain rfl : l = .alloc x 1 := (Prod.mk.inj h).2
    have here := Realizable.Layout.locate hl
    simp [Realizable.Layout.Data,Realizable.Cell,Realizable.Byte] at here
  · simp [set,History.bar,word] at bar
  · change word x = (S.prog.env t).round idx at round
    rw [Launches.env_own,Launches.late] at round
    split at round <;> exact nomatch (Prod.mk.inj round).2
  · exact other alloc
  · change (S.prog.env t).wg = some (word x) at wg
    rw [Launches.env_own,Launches.late] at wg
    split at wg <;> exact nomatch (Prod.mk.inj (Option.some.inj wg)).2

private theorem beside {μ : Nat} {d b : Bool} {a : Access Location Empty .thread}
    (other : a' ≠ some (word x))
    (h : Beside (Placed (set (S.prog.env t) a') op) (set (S.prog.env t) a') s μ d b (.acc a)) :
    word x ∉ a.fp := by
  intro mem
  rcases h with h|⟨_,_,he,_⟩
  · exact separate other (h _ mem)
  simp [he,set,History.meet,word] at mem

private theorem avoid (H : History c S p f a) (ht : t.1.val = 1)
    (other : a' ≠ some (word x))
    (step : Instr.step (set (S.prog.env t) a') s u v op = some (r,z)) : Clear x r := by
  obtain ⟨hp,hm⟩ := Tile.plain H ht
  obtain ⟨hu,pre,sync,post,he,hs,hl,hr⟩ := instr_fp
    (env:=set (S.prog.env t) a') hp step hm
  refine ⟨?_,fun us h1 a h2 mem => separate other (hu _ h1 _ h2 _ mem)⟩
  intro st hst a ha
  rw [he] at hst
  rcases List.mem_append.mp hst with before|late
  · rcases List.mem_append.mp before with early|mid
    · exact beside other (hl _ early _ ha)
    rcases hs with rfl|⟨_,_,_,rfl⟩
    · contradiction
    simp [syncEvs] at mid
    rcases mid with rfl|rfl <;> simp [meetEv] at ha <;> subst a <;>
      simp [set,word,History.meet]
  exact beside other (hr _ late _ ha)

theorem different (H : History c S p f a) (ht : t.1.val = 1) (ne : x ≠ t.2.1.val)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) : Clear x r := by
  refine avoid H ht (a':=(S.prog.env t).alloc) ?_ step
  rw [allocator H ht]
  simp [word,Ne.symm ne]

def independent : Instr Reg → Bool
  | .alloc .. | .dealloc .. | .relinquish | .spin .. | .casSpin .. => false
  | _ => true

set_option maxHeartbeats 1000000 in
theorem ordinary (H : History c S p f a) (ht : t.1.val = 1) (free : independent op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) : Clear x r := by
  have same : Instr.step (set (S.prog.env t) none) s u v op =
      Instr.step (S.prog.env t) s u v op := by
    cases op <;> first | contradiction | rfl
  exact avoid H ht (a':=none) nofun (same.trans step)

end Lachesis.FA4SplitContext.Tile.Matrix.Room
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.ordinary
