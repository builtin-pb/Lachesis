import Kernels.TopkMask.RadixFrame

/-! # K530–539. Publish each nonempty local bin once. -/

namespace Lachesis.TopkMask.Radix
open Front Flow
set_option Elab.async false

variable {S : Launches} (t : S.Thread)

theorem bin_bytes (H : History S) {u : Nat} (hu : u < 256) :
    (S.prog.env t).bytes (.sp .shared) 4 4 (1040 + 4*u) =
      some (Lane.sharedWord t (4*u)) := by
  obtain ⟨_, hc⟩ := H.call t.1
  exact hc.shared_word (H.program _) t.2 (by rw [hc.shared]; omega) (by omega)

theorem bin_addr {b : Regs} {x u : Nat} (hu : u < 256)
    (base : b.lookup x = some (1040 + 4*u)) :
    opd 0 b (.disp x 32 0) = some (1040 + 4*u) := by
  rw [opd, base]
  change some (ofInt 32 (((1040 + 4*u : Nat) : Int) + 0)) = _
  rw [Int.add_zero, ofInt_nat (by omega)]

def send (j : Nat) (tail : Route) : Route :=
  let u := t.2.2.val
  if u < 256 then
    Script.ask 439 fun m x k =>
      let n := (x.own 0).loaded 4 (k.num 0)
      let empty := AluOp.apply (.setp .eq 32 true) [n,0]
      (Action.reads [Lane.sharedWord t (4*u)] x, m,
        if empty = 0 then
          Script.ask 442 fun m y _ =>
            (Action.add (stateWord t (Scan.offset t j)) n (y.own 0) true, m, tail)
        else tail)
  else tail

def publish (j : Nat) (tail : Route) :=
  Bar.sync (S.prog.env t) Site.localBins (send t j tail)

variable {t} {state i phase r d p rank n m : Nat} {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

private theorem send_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (more : Walk n 443 m (addressed t state i phase r d p rank) tail) :
    Walk (n+5) 438 m (addressed t state i phase r d p rank)
      (send t ((4*i+d)%3) tail) := by
  have h := H.ofText t
  let u := t.2.2.val
  let j := (4*i+d)%3
  let b := addressed t state i phase r d p rank
  have live := addressed_live t state i phase r d p rank
  have low : b.all (fun z => Nat.blt z.1 363) := rfl
  have pred : b.lookup 306 = some (ind (255 < u)) := rfl
  dsimp only [send]
  split
  · rename_i hu
    have elem : (S.prog.env t).elems (.sp .shared) 4 1 (1040 + 4*u) =
        some [Lane.sharedWord t (4*u)] := by rw [Env.elems_one, bin_bytes t H hu]; rfl
    refine Go.past (pc := 438) h rfl rfl pred (ind_zero (by unfold u; omega)) ?_
    refine Action.load (pc := 439) h rfl rfl (bin_addr hu rfl) elem ?_
    intro x k
    refine ⟨some 439, _, Script.asked x k rfl, ?_⟩
    let v := (x.own 0).loaded 4 (k.num 0)
    let empty := AluOp.apply (.setp .eq 32 true) [v,0]
    refine Go.alu (pc := 440) (ns := [v,0]) (w := empty) h rfl rfl rfl rfl rfl rfl ?_
    split
    · rename_i nonzero
      refine Go.past (pc := 441) h rfl rfl (w := empty) rfl nonzero ?_
      have base : ((364,empty)::(363,v)::b).lookup 362 =
          some (groupBase t state + Scan.offset t j) := rfl
      obtain ⟨addr, mem⟩ := Scan.global_at H hc (Nat.mod_lt _ (by decide)) hu base
      refine Action.atom (pc := 442) (v := v) h rfl rfl addr rfl mem ?_
      intro y z
      refine ⟨some 442, tail, Script.asked { Told.all with own := fun _ => y } .all rfl, ?_⟩
      exact Go.sel (Lane.Count.restore 3 rfl low live) more
    · rename_i zero
      exact Go.taken (pc := 441) h rfl rfl (w := empty) rfl zero
        (Go.sel (Lane.Count.restore 2 rfl low live) (more.mono (by omega)))
  · rename_i hu
    exact Go.taken (pc := 438) h rfl rfl pred (ind_ne.mpr (by unfold u; omega)) (more.mono (by omega))

theorem publish_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (more : Walk (n+1) 443 (m+1) (addressed t state i phase r d p rank) tail) :
    Walk (n+11) Site.localBins m (frame t state i phase r d p rank)
      (publish t ((4*i+d)%3) tail) := by
  have h := H.ofText t
  let u := t.2.2.val
  let j := (4*i+d)%3
  let base := groupBase t state
  have hj : j < 3 := Nat.mod_lt _ (by decide)
  have hu : u < 1024 := H.tid t
  have fit : base + 1024*j + 4*u < 2^64 := by
    have := global_below H.accepts hc.slots.1
    have := H.cta t
    have := hc.groups_bounds.2.1
    unfold u base groupBase
    omega
  refine Bar.go (pc := Site.localBins) H rfl rfl ?_
  refine Go.alu (pc := 434) (ns := [j,1024]) (w := 1024*j) h rfl rfl rfl rfl rfl
    ((a_wide (by omega) (by decide)).trans (Nat.mul_comm ..)) ?_
  refine Go.alu (pc := 435) (ns := [base,1024*j]) (w := base+1024*j) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc := 436) (ns := [u,4]) (w := 4*u) h rfl rfl rfl rfl rfl
    ((a_wide (by omega) (by decide)).trans (Nat.mul_comm ..)) ?_
  refine Go.alu (pc := 437) (ns := [base+1024*j,4*u]) (w := base + Scan.offset t j)
    h rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_add, Nat.mod_eq_of_lt fit]
    unfold Scan.offset u
    omega
  refine Go.sel ?_ (send_go H hc more)
  exact ⟨rfl, Lane.Count.restore (bound := 359) 4 rfl rfl (frame_live t state i phase r d p rank)⟩

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.publish_go
