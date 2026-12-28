import Kernels.FA4Backward.Main.NamedCases
import Kernels.FA4Backward.Main.NamedPending

/-! # Participant intervals at role dispatch

Barrier four belongs to the reduction warps. The two groups computing
dS share barrier three and use separate barriers for the final spills.
Both roles and the issuer also meet at barrier five. -/

namespace Lachesis.Backward.Main.Named.Site
open Front Setup Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread} {f g : List Act}
  {pc i j : Nat} {w : Bool} {x : Grad} {a : Act}

theorem cat (l : ∀ a ∈ f, Site t a) (r : ∀ a ∈ g, Site t a) :
    ∀ a ∈ f++g, Site t a := by
  intro a ha; exact (List.mem_append.mp ha).elim (l a) (r a)

theorem head (x : Site t a) (l : ∀ b ∈ f, Site t b) :
    ∀ b ∈ a::f, Site t b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact x
  exact l _ hb

theorem empty : ∀ a ∈ ([] : List Act), Site t a := by simp

theorem skip {p : Prop} [Decidable p] (l : ∀ a ∈ f, Site t a) :
    ∀ a ∈ gate p f, Site t a := by
  unfold gate
  split
  · exact l
  simp

theorem pick (l : ∀ a ∈ f, Site t a) :
    ∀ a ∈ picked D t pc f, Site t a :=
  head .elect (skip l)

theorem loop {f : Nat → List Act} {ns : List Nat}
    (l : ∀ i, ∀ a ∈ f i, Site t a) : ∀ a ∈ ns.flatMap f, Site t a := by
  intro a ha
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp ha
  exact l _ _ hit

theorem single (s : Site t a) : ∀ b ∈ [a], Site t b := head s empty

theorem five (h : warp t < 13) : Site t (.barrier t pc 5 416 w) := by
  unfold warp at h
  exact .bar (b:=5) ⟨by decide,Nat.zero_le _,show tid t < 416 by omega⟩ (fun _ => rfl)

theorem three (h : 4 ≤ warp t ∧ warp t < 12) : Site t (.barrier t pc 3 256 true) := by
  unfold warp at h
  exact .bar (b:=3) ⟨by decide,show 128 ≤ tid t by omega,show tid t < 384 by omega⟩ nofun

theorem four (h : warp t < 4) : Site t (Reduce.arrive4 t pc) := by
  unfold warp at h
  exact .bar (b:=4) ⟨by decide,Nat.zero_le _,show tid t < 128 by omega⟩ nofun

theorem spillBarrier (h : 4 ≤ warp t ∧ warp t < 12) :
    Site t (.barrier t pc (Final.bid t) 128 true) := by
  have id : (Final.bid t).val = warp t/4%2 + 1 := rfl
  unfold warp at h id
  by_cases lt : tid t < 256
  · have eq : Final.bid t = 2 := Fin.ext (show (Final.bid t).val = 2 by omega)
    rw [eq]
    exact .bar (b:=2) ⟨by decide,show 128 ≤ tid t by omega,lt⟩ nofun
  have eq : Final.bid t = 1 := Fin.ext (show (Final.bid t).val = 1 by omega)
  rw [eq]
  exact .bar (b:=1) ⟨by decide,show 256 ≤ tid t by omega,show tid t < 384 by omega⟩ nofun

theorem spill (h : 4 ≤ warp t ∧ warp t < 12) :
    ∀ a ∈ Final.syncActs t pc, Site t a :=
  head .plain (single (spillBarrier h))

theorem finishSpill (h : 4 ≤ warp t ∧ warp t < 12) :
    ∀ a ∈ Final.finishStrip t pc, Site t a :=
  head (spillBarrier h) (single .warpBarrier)

open private Common program from Kernels.FA4Backward.Main.NamedPending in
theorem common (D : Setup S) (t : S.Thread) :
    ∀ a ∈ prologue D t ++ [firstAction t], Site t a := by
  intro a ha
  cases program D t a ha with
  | start | fence | seed => exact .plain
  | first => exact .first
  | broadcast => exact .broadcast
  | elect => exact .elect
  | send => exact .send
  | recv => exact .recv

theorem reduce (D : Setup S) (h : warp t < 4) : ∀ a ∈ Reduce.program D t, Site t a := by
  have fiveOk := show warp t < 13 by omega
  refine cat ?_ (cat (loop ?_) ?_)
  · exact head (five fiveOk) (head .broadcast (single .broadcast))
  · intro i
    refine cat (cat ?_ ?_) (loop ?_)
    · exact head .plain (head .plain (head .tcLoad (single .tcLoad)))
    · exact head .tcWait (head .plain (head .warpBarrier
        (head .plain (head .plain (pick (single .plain))))))
    intro j
    exact cat (cat (head .plain (head .plain (head .plain (single (four h)))))
      (skip (cat (pick (single .plain)) (head .plain (head .plain (single .plain))))))
      (single (four h))
  exact cat (skip (single .plain))
    (head (four h) (head .plain (head (five fiveOk) (single .plain))))

private theorem burst : ∀ a ∈ Final.burst t pc x i, Site t a := by
  unfold Final.burst
  refine head .tcLoad (head .tcWait ?_)
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact .plain

private theorem issue : ∀ a ∈ Final.issue D t pc x i, Site t a := by
  dsimp only [Final.issue]
  refine skip ?_
  split
  · exact cat (pick (single .plain)) (head .plain (single .plain))
  exact pick (single .plain)

private theorem ready : ∀ a ∈ Final.ready t i, Site t a :=
  cat (head .plain (single .plain)) (skip (head .plain (single .plain)))

theorem final (D : Setup S) (h : 4 ≤ warp t ∧ warp t < 12) :
    ∀ a ∈ Final.program D t, Site t a := by
  unfold Final.program Final.path Final.v0 Final.v1 Final.k0 Final.k1
  repeat' first
    | exact burst
    | exact issue
    | exact spill h
    | exact finishSpill h
    | exact ready
    | exact single (five (by omega))
    | exact single .plain
    | exact pick (single .plain)
    | refine cat ?_ ?_

end Lachesis.Backward.Main.Named.Site
#print axioms Lachesis.Backward.Main.Named.Site.reduce
#print axioms Lachesis.Backward.Main.Named.Site.final
