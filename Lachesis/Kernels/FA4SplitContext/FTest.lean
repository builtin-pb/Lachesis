import Kernels.FA4SplitContext.FTraffic
import Kernels.FA4SplitContext.FAway

/-! # Both events of a recognized wait loop -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr pc : Nat} {d : Src Reg}
  (H : History c S p f a) (ht : t.1.val = 1)

private theorem observations {fps : List Location} {odd : Bool} {o : Rd} {test wait}
    (word : (∀ l ∈ fps, Away l) ∨
      ∃ e, fps = shared t.2.1.val (W15.offset e) 8 ∧ (e = false → Gets pc)) :
    Verified t pc ⟨[[.acc ⟨fps,.read (.strong .relaxed .cta) (.test (.parity odd)) test⟩],
        [.acc ⟨fps,.read (.strong o .cta) (.wait (.parity odd)) wait⟩]],[]⟩ := by
  constructor
  · intro k st hs a ha
    have lt : k < 2 := (List.getElem?_eq_some_iff.mp hs).1
    interval_cases k <;> cases hs <;> cases List.mem_singleton.mp ha
    all_goals
      rcases word with ok|⟨e,rfl,gets⟩
      · exact .safe ok
      exact .sample e gets rfl
  simp

include H ht in
theorem wait_traffic {o i par body p' pos hint}
    (ha : s.val (S.prog.env t) d = some addr)
    (where_ : outside addr 8 ∨ addr = 3392 ∧ Gets pc ∨ addr = 3400)
    (h : Instr.step (S.prog.env t) s u v (.waitLoop o .cta i d .parity par body p' pos hint) =
        some (r,z)) : Verified t pc r := by
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨fp,hf,_,_,_,_,_,_,_,_,rfl,_⟩ := h
  apply observations
  rcases where_ with away|⟨rfl,gets⟩|rfl
  · exact .inl (away_bytes H ht (.inl rfl) hf away)
  · exact .inr ⟨false,Option.some.inj (hf.symm.trans (mail H ht).full),fun _ => gets⟩
  exact .inr ⟨true,Option.some.inj (hf.symm.trans (mail H ht).empty),nofun⟩

end Lachesis.FA4SplitContext.Tile
