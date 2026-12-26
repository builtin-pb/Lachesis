import Kernels.TopkMask.RadixVisit

/-! # K499–528. Build a local histogram by pairs -/

namespace Lachesis.TopkMask.Radix.Local
open Front Flow
open Lane (countVisits)
set_option Elab.async false

variable {S : Launches} {t : S.Thread} {state i phase r d p rank j n m : Nat}
  {bad : Record → Prop} {tail : Route}

def running (t : S.Thread) (state i phase r d p rank j : Nat) : Regs :=
  (326,cursor 1 t.2.2.val j)::(325,mask d)::frame t state i phase r d p rank

theorem running_live : Keeps (running t state i phase r d p rank j)
    (running t state i phase r d p rank j) := by
  exact ⟨rfl, rfl, Lane.Count.restore (bound := 325) 2 rfl rfl
    (frame_live t state i phase r d p rank)⟩

private theorem back (H : History S) (hj : j < countVisits t) :
    AluOp.apply (.setp .lt 32 false)
      [cursor 1 t.2.2.val (j+2), span S.launches[t.1].ℓ (t.2.1.val % 3)] =
      ind (j+2 < countVisits t) := by
  obtain ⟨_, hc⟩ := H.call t.1
  obtain ⟨lo, hi, _⟩ := hc.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  have := Lane.Count.offset H hj
  rw [a_ltu, Nat.mod_eq_of_lt (by rw [cursor_pair]; omega), Nat.mod_eq_of_lt (by omega)]
  have test : cursor 1 t.2.2.val (j+2) < span S.launches[t.1].ℓ (t.2.1.val % 3) ↔
      j+2 < countVisits t := cursor_lt (.inl rfl) lo (H.tid t)
  simp only [test]

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

private theorem pair_go (H : History S) (hj : j+1 < countVisits t)
    (par : j%2 = countVisits t % 2)
    (more : Walk n (if j+2 = countVisits t then Site.localBins else 408) m
      (running t state i phase r d p rank (j+2)) (remaining t d p tail (j+2))) :
    Walk (n+27) 408 m (running t state i phase r d p rank j) (remaining t d p tail j) := by
  have h := H.ofText t
  let u := t.2.2.val
  let x := cursor 1 u j
  let y := AluOp.apply (.shl 32) [x,2]
  let z := 1040 + 4*x
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  let bank := running t state i phase r d p rank j
  let localRegs := (341,z+2080)::(340,z)::(339,1040)::(338,y)::bank
  have first : j < countVisits t := by omega
  have hx : x < 57588 := Lane.Count.offset H first
  have keep : Keeps localRegs localRegs := by
    exact ⟨rfl, rfl, rfl, rfl, Lane.Count.restore (bound := 338) 4 rfl rfl running_live⟩
  have next : opd 0 localRegs (.disp 341 32 4096) =
      some (1040 + (2080 + 4 * cursor 1 u (j+1))) := by
    change some (ofInt 32 (((z+2080 : Nat) : Int) + 4096)) = _
    rw [cursor_next]
    exact congrArg some (ofInt_add (by unfold z x; omega) (by unfold x at hx; omega))
  refine Go.alu (pc := 408) (ns := [x,2]) (w := y) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 409) (ns := [1040]) (w := 1040) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 410) (ns := [1040,y]) (w := z) h rfl rfl rfl rfl rfl
    (Lane.Count.address hx) ?_
  refine Go.alu (pc := 411) (ns := [z,2080]) (w := z+2080) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by unfold z; omega))) ?_
  rw [step first, step hj]
  refine visit_go (pc := 412) (x := 342) (stop := 421) (a := .disp 340 32 2080)
    H first (.inr (.inl rfl)) (VectorPass.tag_first par) (VectorPass.tag_first par)
    (.inr rfl) rfl rfl rfl (Lane.Count.at_key hx rfl) rfl keep ?_
  refine visit_go (pc := 421) (x := 350) (stop := 430) (a := .disp 341 32 4096)
    H hj (.inr (.inr rfl)) (VectorPass.tag_second par) (VectorPass.tag_second par)
    (.inr rfl) rfl rfl rfl next rfl keep ?_
  let x' := cursor 1 u (j+2)
  let test := ind (j+2 < countVisits t)
  refine Go.alu (pc := 430) (ns := [x,2048]) (w := x') h rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_add, Nat.mod_eq_of_lt (by omega)]
    unfold x' x
    rw [cursor_pair]
  refine Go.alu (pc := 431) (ns := [x',L]) (w := test) h rfl rfl rfl rfl rfl (back H first) ?_
  have resume : Keeps ((358,test)::(326,x')::localRegs)
      (running t state i phase r d p rank (j+2)) := by
    exact ⟨rfl, rfl, Lane.Count.restore (bound := 325) 8 rfl rfl
      (frame_live t state i phase r d p rank)⟩
  split at more
  · rename_i exit
    exact Go.past (pc := 432) (w := test) h rfl rfl rfl (ind_zero (by omega)) (Go.sel resume more)
  · rename_i again
    exact Go.taken (pc := 432) (w := test) h rfl rfl rfl (ind_ne.mpr (by omega)) (Go.sel resume more)

/-- At least one pair always runs. A thread uses at most 57 keys,
so 28 pair iterations suffice for every launch admitted by the call. -/
theorem pairs_go (H : History S)
    (more : Walk n Site.localBins m (frame t state i phase r d p rank) tail) :
    Walk (n+758) 406 m (running t state i phase r d p rank (countVisits t%2))
      (remaining t d p tail (countVisits t%2)) := by
  let N := countVisits t
  let P := fun j k => Walk k (if j = N then Site.localBins else 408) m
    (running t state i phase r d p rank j) (remaining t d p tail j)
  have last : P N n := by
    dsimp only [P, N]
    rw [done, ite_eq_left rfl]
    exact Go.sel (Lane.Count.restore (bound := 325) 2 rfl rfl
      (frame_live t state i phase r d p rank)) more
  have each : P (N%2) (n + 27*(N/2)) := by
    refine VectorPass.pairs (cost := 27) last ?_
    intro j k hj parity next
    dsimp only [P]
    rw [ite_eq_right (by omega : j ≠ N)]
    exact pair_go H hj parity next
  obtain ⟨hn, bound⟩ : 37 ≤ N ∧ N ≤ 57 := Lane.Count.visits H t
  dsimp only [P] at each
  rw [ite_eq_right (by omega : N%2 ≠ N)] at each
  have h := H.ofText t
  have chk : AluOp.apply (.setp .lt 32 false) [Lane.Count.remaining t,1024] = 0 := by
    have := Lane.Count.bounds H t
    rw [a_ltu, ind_eq]
    omega
  refine Go.alu (pc := 406) (ns := [Lane.Count.remaining t,1024]) (w := 0)
    h rfl rfl rfl rfl rfl chk ?_
  refine Go.past (pc := 407) (w := 0) h rfl rfl rfl rfl ?_
  exact Go.sel (Lane.Count.restore (bound := 337) 1 rfl rfl running_live) (each.mono (by omega))

end Lachesis.TopkMask.Radix.Local
#print axioms Lachesis.TopkMask.Radix.Local.pairs_go
