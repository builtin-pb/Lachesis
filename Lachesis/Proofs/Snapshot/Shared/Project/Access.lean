import Proofs.Snapshot.Shared.Project.Law
import Proofs.Kit.Warp.NoShared

/-!
# Inverting the source of an access

The same inversion works for the issuing thread and each unit it
starts. A disabled guard or an instruction skipped after a failure
cannot supply a byte. The unobserved instructions can often be ruled
out by erasing shared memory from their environment.
-/

namespace Lachesis.Project

open Front Flow

variable {L : Type} {r : StepOut L} {l : L} {w : Bool} {s z : State} {e : Env Nat L}
    {g : Guard Nat} {i : Instr Nat}

/-- An access to one location in a record, classified by whether it writes. -/
inductive Touch (r : StepOut L) (l : L) (w : Bool) : Prop
  | own {st : List (Ev L)} {a : Access L Empty .thread} :
      st ∈ r.own → .acc a ∈ st → l ∈ a.fp → a.op.writes = w → Touch r l w
  | unit {u : List (Access L Nat .unit)} {a : Access L Nat .unit} :
      u ∈ r.unit → a ∈ u → l ∈ a.fp → a.op.writes = w → Touch r l w

theorem Touch.issued (hit : Touch r l w) (next : Issued e s r z) :
    ∃ g i, e.code[s.pc]? = some (g,i) ∧ g.eval e s = some true ∧ Took e s i r z := by
  have ne : r ≠ ⟨[],[]⟩ := by
    intro eq
    subst r
    cases hit <;> contradiction
  rcases next with h | ⟨_,eq,_⟩
  · cases site : e.code[s.pc]? with
    | none => simp [Valid,site] at h
    | some line =>
      obtain ⟨g,i⟩ := line
      unfold Valid at h
      rw [site] at h
      rcases post_of_step h with took | ⟨_,eq,_⟩
      · exact ⟨g,i,rfl,took⟩
      · contradiction
  contradiction

def avoidsShared : Instr Nat → Bool
  | .alu .. | .shfl .. | .elect .. | .unpack .. | .clcQuery .. | .bra ..
  | .prefetchMap .. | .fence .. | .cluArrive .. | .cluWait | .policy ..
  | .barWarp .. | .mapa .. | .bar .. | .relinquish | .dealloc .. | .tcLd ..
  | .groupCommit .. | .asyncWait .. | .tcWait .. | .exit => true
  | _ => false

private theorem preserves (h : avoidsShared i) (e : Env Nat Loc) (c : Lachesis.Choice i) :
    Instr.step (Warp.hideShared e) s i c = Instr.step e s i c := by
  cases i <;> try contradiction
  all_goals rfl

theorem Touch.shared {ℓ : KLaunch} {d : KDecoded} {t c v off : Nat} {name : String}
    {out : StepOut Loc} (hit : Touch out (.byte name (some (v,none)) off) w)
    (run : Took (ℓ.env d c t) s i out z) : avoidsShared i = false := by
  cases he : avoidsShared i with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x,hx⟩ := run
    obtain ⟨own,unit⟩ := Warp.noShared (name := name) (home := v) (byte := off)
      ((preserves (s := s) he (ℓ.env d c t) x).trans hx)
    cases hit with
    | own hs ha m _ => exact own _ hs _ ha m
    | unit hu ha m _ => exact unit _ hu _ ha m

end Lachesis.Project
