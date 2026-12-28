import Kernels.FA4SplitContext.FBarRegs

/-! # Refining dispatch edges with live guard operands -/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Flow Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record}

def gates : List Live :=
  [⟨43,31,5309,id⟩,⟨143,182,183,fun w => if w > 13 then 1 else 0⟩,
    ⟨144,184,185,fun w => if w = 12 then 1 else 0⟩,
    ⟨145,186,187,fun w => if w = 13 then 1 else 0⟩,
    ⟨1663,2164,2165,fun w => if w > 7 then 1 else 0⟩,
    ⟨2981,3319,3320,fun w => 4*(w/4)⟩,
    ⟨2982,3320,3321,fun w => if w/4 = 2 then 0 else 1⟩]

set_option maxHeartbeats 6100000 in
set_option maxRecDepth 65536 in
theorem closed : Live.Closed gates := by
  have all : (List.range 5309).all (fun pc =>
      Live.check gates pc (lineAt pc).2) = true := by decide +kernel
  exact fun pc hp => List.all_eq_true.mp all _ (List.mem_range.mpr hp)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 65536 in
theorem births {w : Nat} (hw : w < 16) :
    ∀ d ∈ gates, d.hi ≤ 5309 ∧ Live.birth gates w d := by
  have all : (List.range 16).all (fun w =>
      gates.all (fun d => Nat.ble d.hi 5309 && Live.birth gates w d)) = true := by
    decide +kernel
  intro d hd
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all _ (List.mem_range.mpr hw)) _ hd
  exact ⟨Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩

theorem seed {tid x : Nat} (pc : s.pc = 31) (kn : Knows s (baseRegs c tid x (tid/32))) :
    Live.Known gates (tid/32) s := by
  intro d hd on_
  rw [pc] at on_
  rcases List.mem_cons.mp hd with rfl|rest
  · exact kn rfl
  have no : gates.tail.all (fun b => !b.on 31) = true := by decide +kernel
  have bad := List.all_eq_true.mp no d rest
  rw [on_] at bad
  contradiction

def direction (b : Regs) : Guard Reg → Option Bool
  | none => some true
  | some (r,true) => (b.lookup r).map (· != 0)
  | _ => none

def edges (w pc : Nat) (line : Flow.Line) :=
  match line with
  | (g,.bra dst) => match direction (Live.bank gates pc w) g with
    | some true => [dst]
    | some false => [pc+1]
    | none => targets pc 5311 (.bra dst)
  | _ => targets pc 5311 line.2

private theorem guard_ok {w : Nat} {g : Guard Reg} {v : Bool}
    (reg : Live.Known gates w s)
    (d : direction (Live.bank gates s.pc w) g = some v) :
    g.eval (S.prog.env t) s = some v := by
  cases g with
  | none => exact d
  | some g =>
    obtain ⟨x,_|_⟩ := g
    · contradiction
    obtain ⟨y,h,rfl⟩ := Option.map_eq_some_iff.mp d
    simp [Guard.eval,TState.val,reg.knows h]

theorem follow {w : Nat} (H : History c S p f a) (ht : t.1.val = 1)
    (reg : Live.Known gates w s) (step : Next (S.prog.env t) s r z) :
    z.pc ∈ edges w s.pc (lineAt s.pc) := by
  obtain ⟨_,hc,mem,_⟩ := decoded_step H ht step
  unfold edges
  split
  · rename_i g dst eq
    rw [eq] at hc mem
    cases hd : direction (Live.bank gates s.pc w) g with
    | none => exact mem
    | some v =>
      have yes := guard_ok (t:=t) reg hd
      cases v
      · obtain ⟨can,after⟩ := Flow.skip hc yes
        obtain ⟨_,rfl⟩ := after _ _ (real step ⟨_,_,can⟩)
        exact .head _
      have can : Can (S.prog.env t) s (.bra dst) := ⟨.all,.all,_,_,rfl⟩
      obtain ⟨_,_,did⟩ := took hc yes (real step (can.valid hc yes))
      cases did
      exact .head _
  exact mem

end Lachesis.FA4SplitContext.Tile.Visit
