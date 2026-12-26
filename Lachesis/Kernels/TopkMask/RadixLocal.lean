import Kernels.TopkMask.RadixPairs

/-! # K469–498. Clear this block's bins and handle an odd first key -/

namespace Lachesis.TopkMask.Radix.Local
open Front Flow
open Lane (countVisits)
set_option Elab.async false

variable {S : Launches} {t : S.Thread} {state i phase r d p rank n m : Nat}
  {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

private theorem single_go (H : History S) (odd : countVisits t % 2 = 1)
    (more : Walk n 406 m (running t state i phase r d p rank 1) (remaining t d p tail 1)) :
    Walk (n+10) 396 m
      ((327,3120 + 4*t.2.2.val)::running t state i phase r d p rank 1)
      (remaining t d p tail 0) := by
  have hu := H.tid t
  have hj : 0 < countVisits t := by have := Lane.Count.visits H t; omega
  rw [step hj]
  refine visit_go (pc := 396) (x := 328) (stop := 406) (a := .disp 327 32 0)
    H hj (.inl rfl) (VectorPass.tag_single odd) (VectorPass.tag_single odd)
    (.inl rfl) rfl rfl rfl ?_ rfl ?_ ?_
  · change some (ofInt 32 (((3120 + 4*t.2.2.val : Nat) : Int) + 0)) = _
    rw [Int.add_zero, ofInt_nat (by omega)]
    simp [cursor]
    omega
  · exact ⟨rfl,Lane.Count.restore (bound := 327) 1 rfl rfl running_live⟩
  · exact Go.sel (Lane.Count.restore (bound := 327) 1 rfl rfl running_live) more

private theorem odd_go (H : History S) (hd : d < 4)
    (more : Walk n 406 m (running t state i phase r d p rank (countVisits t%2))
      (remaining t d p tail (countVisits t%2))) :
    Walk (n+21) 385 m (frame t state i phase r d p rank) (remaining t d p tail 0) := by
  have h := H.ofText t
  let u := t.2.2.val
  have hu : u < 1024 := H.tid t
  let diff := Lane.Count.remaining t
  let bit := AluOp.apply (.and 32) [diff,1024]
  let test := AluOp.apply (.setp .ne 32 true) [bit,0]
  have live := frame_live t state i phase r d p rank
  refine Go.alu (pc := 385) (ns := [diff,1024]) (w := bit) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 386) (ns := [bit,0]) (w := test) h rfl rfl rfl rfl rfl rfl ?_
  refine mask_setup h hd rfl rfl ?_
  refine Go.alu (pc := 392) (ns := [u]) (w := cursor 1 u 0) h rfl rfl rfl rfl rfl
    (by simp [cursor]) ?_
  refine Go.bra (pc := 393) (w := test) h rfl rfl rfl ?_ ?_
  · intro even
    have hnot := mt (Lane.Count.odd t).mpr even
    have hn : countVisits t % 2 = 0 := by omega
    rw [hn] at more
    refine Go.sel ?_ (more.mono (by omega))
    exact ⟨rfl, rfl, Lane.Count.restore (bound := 319) 8 rfl rfl live⟩
  · intro yes
    have odd := (Lane.Count.odd t).mp yes
    rw [odd] at more
    refine Go.alu (pc := 394) (ns := [u,1024]) (w := cursor 1 u 1) h rfl rfl rfl rfl rfl ?_ ?_
    · change (u ||| 2^10) % 2^32 = _
      rw [Nat.or_two_pow_eq_add_of_lt hu, Nat.mod_eq_of_lt (by omega)]
      simp [cursor]
    refine Go.alu (pc := 395) (ns := [u,4294967284,3120+16*u]) (w := 3120+4*u)
      h rfl rfl rfl rfl rfl (scalar_start hu) ?_
    refine Go.sel ?_ (single_go H odd more)
    exact ⟨rfl, rfl, rfl, Lane.Count.restore (bound := 319) 10 rfl rfl live⟩

def script (t : S.Thread) (d p : Nat) (tail : Route) : Route :=
  let after := Bar.sync (S.prog.env t) Site.emptyBins (remaining t d p tail 0)
  if t.2.2.val < 256 then
    Script.put 381 (Action.writes .weak [Lane.sharedWord t (4*t.2.2.val)] [0]) after
  else after

private theorem entry_go (H : History S)
    (more : Walk (n+1) 385 (m+1) (frame t state i phase r d p rank) (remaining t d p tail 0)) :
    Walk (n+7) 379 m (frame t state i phase r d p rank) (script t d p tail) := by
  let b := frame t state i phase r d p rank
  let u := t.2.2.val
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  have live := frame_live t state i phase r d p rank
  have h := H.ofText t
  have start : Walk (n+4) 382 m b (Bar.sync (S.prog.env t) Site.emptyBins (remaining t d p tail 0)) := by
    refine Go.alu (pc := 382) (ns := [u,L]) (w := 0)
      h rfl rfl rfl rfl rfl (Lane.Count.enter H t) ?_
    refine Bar.go (pc := Site.emptyBins) H rfl rfl ?_
    refine Go.past (pc := 384) (w := 0) h rfl rfl rfl rfl ?_
    exact Go.sel (Lane.Count.restore (bound := 318) 1 rfl rfl live) more
  have pred : b.lookup 306 = some (ind (255<u)) := rfl
  dsimp only [script]
  split
  · rename_i hu
    have elem : (S.prog.env t).elems (.sp .shared) 4 1 (1040+4*u) =
        some [Lane.sharedWord t (4*u)] := by rw [Env.elems_one, bin_bytes t H hu]; rfl
    refine Go.past (pc := 379) h rfl rfl pred (ind_zero (by unfold u; omega)) ?_
    refine Go.alu (pc := 380) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    exact Action.store (pc := 381) (vs := [0]) h rfl rfl (bin_addr hu rfl) rfl elem
      Script.puts (Go.sel (Lane.Count.restore (bound := 317) 1 rfl rfl live) start)
  · rename_i hu
    exact Go.taken (pc := 379) h rfl rfl pred (ind_ne.mpr (by unfold u; omega)) (start.mono (by omega))

/-- All admitted lane spans reach the paired loop. The optional
singleton and the pairs together account for every staged key. -/
theorem go (H : History S) (hd : d < 4)
    (more : Walk (n+1) Site.localBins (m+1) (frame t state i phase r d p rank) tail) :
    Walk (n+786) 379 m (frame t state i phase r d p rank) (script t d p tail) := by
  exact entry_go (n := n+779) H (odd_go H hd (pairs_go H more))

end Lachesis.TopkMask.Radix.Local
#print axioms Lachesis.TopkMask.Radix.Local.go
