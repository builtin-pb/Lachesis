import Kernels.FA4SplitContext.MatrixSlotStep

/-! # Earlier arrivals and possible reuse of barrier two -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location}


def Hit (H : History c S p f a) (t : S.Thread) (i m : Nat) : Prop :=
  ∃ s u w, (H.runs t)[i]? = some (mark (S.prog.env t) s u w) ∧
    rank (t.2.2.val/32) (region s.pc) = m ∧ (m=0 → w=true)

theorem Hit.pc {u : Told} {w : Bool}
    (h : Hit H t i m) (hr : (H.runs t)[i]? = some (mark (S.prog.env t) s u w)) :
    rank (t.2.2.val/32) (region s.pc) = m := by
  obtain ⟨s',u',w',hr',eq,_⟩ := h
  let pc (r : Record) := match r.own with
    | (.meet _ v _ :: _) :: _ => v.site
    | _ => 0
  have same : s.pc = s'.pc := congrArg pc (Option.some.inj (hr.symm.trans hr'))
  rwa [same]

theorem Hit.used (h : Hit H t i m) (hr : (H.runs t)[i]? = some r)
    (ht : t.1.val = 1) : ¬FreeAt 2 r := by
  obtain ⟨s,u,w,hr',_,_⟩ := h
  cases Option.some.inj (hr.symm.trans hr')
  intro free
  have two : (mark (S.prog.env t) s u w).own[2]? = some
      [.acc ⟨[(S.prog.env t).bar 2],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (416,none) 0 416 1) none (u.own 2)⟩] := by
    cases w <;> rfl
  apply free.1 _ (List.mem_of_getElem? two) _ (.head _) 1 t.2.1.val
  rw [History.bar,ht]
  exact .head _

theorem selected {pc tid : Nat} {w : Bool} (ok : allowed (tid/32) (region pc))
    (site : (if w then syncPC pc else retired pc) = true) :
    tid < 416 ∧ visiting pc ∧ rank (tid/32) (region pc) < 2 ∧
      (rank (tid/32) (region pc) = 0 → w = true) := by
  cases w
  · simp only [Bool.false_eq_true,↓reduceIte,retired,Bool.or_eq_true,Nat.beq_eq] at site
    rcases site with rfl|rfl <;>
      simp [region,allowed,visiting,retired,rank,Nat.beq_eq,Nat.blt_eq] at ok ⊢ <;> omega
  simp [syncPC] at site
  rcases site with rfl|rfl|rfl|rfl <;>
    simp [region,allowed,visiting,syncPC,rank,Nat.beq_eq,Nat.blt_eq] at ok ⊢ <;> omega

set_option maxRecDepth 8192 in
theorem prior_sync (ht : t.1.val = 1) (step : Next (S.prog.env t) s r z)
    (hr : (H.runs t)[i]? = some r) (small : z.pc < 5309)
    (site : visiting s.pc) (zero : rank (t.2.2.val/32) (region s.pc) = 0) :
    Hit H t i 0 := by
  have line : lineAt s.pc = (none,op true) := by
    simp [visiting,syncPC,retired,Nat.beq_eq] at site
    rcases site with (eq|eq)|eq|eq|eq|eq <;> rw [eq] at zero ⊢ <;> first | rfl | contradiction
  have here := (decoded_step H ht step).2.1
  rw [line] at here
  have can : Can (S.prog.env t) s (op true) :=
    ⟨.all,.all,_,_,perform _ (units H ht).1 _ _ _ _⟩
  obtain ⟨u,d,did⟩ := took here rfl (Combine.Control.real step (can.valid here rfl))
  rw [perform _ (units H ht).1] at did
  split at did <;> cases did
  · exact ⟨s,u,true,hr,zero,fun _ => rfl⟩
  change (S.prog.env t).code.length < 5309 at small
  rw [(code H ht).1,forward.body] at small
  simp at small

structure Prior (H : History c S p f a) (t : S.Thread) (i m : Nat) : Prop where
  below : ∀ j < i, ∀ n, Hit H t j n → n < m
  early : m = 1 → ∃ j < i, Hit H t j 0

end Lachesis.FA4SplitContext.Tile.Matrix.Gate
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.prior_sync
