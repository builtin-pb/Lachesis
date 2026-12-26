import Kernels.TopkMask.RadixVote

/-! # Electing a byte and starting the next pass, K688–718

Three block barriers separate the default pair, the winning lane's pair
and the leader's update of the prefix. -/

namespace Lachesis.TopkMask.Radix.Election
open Front Flow
set_option Elab.async false

variable {S : Launches} (t : S.Thread)

def lead (d p : Nat) (tail : Route) : Route :=
  if t.2.2.val = 0 then
    Script.ask 575 fun m x k =>
      let digit := (x.own 0).loaded 4 (k.num 0)
      let residual := (x.own 1).loaded 4 (k.num 1)
      let shifted := AluOp.apply (.shl 32) [digit,24-8*d]
      let pivot := AluOp.apply (.or 32) [shifted,p]
      (Action.reads (pair t 2056) x, m,
       Script.put 578 (Action.writes .weak (pair t 2048) [pivot,residual]) tail)
  else tail

def init (rank : Nat) (tail : Route) : Route :=
  if t.2.2.val = 0 then
    Script.put 559 (Action.writes .weak (pair t 2056) [0,rank]) tail
  else tail

def script (d p rank : Nat) (tail : Route) : Route :=
  let e := S.prog.env t
  let result := Bar.sync e Site.voted (lead t d p (Bar.sync e Site.prefixReady tail))
  init t rank (Bar.sync e Site.fallback (vote t rank result))

variable {t} {n m rank d p u : Nat} {b : Regs} {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

private theorem lead_go (H : History S) (hb : Scan.Inputs t b)
    (other : b.lookup 374 = some (ind (t.2.2.val ≠ 0)))
    (shift : b.lookup 310 = some (24-8*d)) (pivot : b.lookup 311 = some p)
    (more : Walk n Site.prefixReady m b tail) :
    Walk (n+5) 574 m b (lead t d p tail) := by
  have h := H.ofText t
  unfold lead
  split
  · rename_i first
    refine Go.past (pc := 574) h rfl rfl other (ind_zero (not_not.mpr first)) ?_
    refine Action.load (pc := 575) h rfl rfl rfl (pair_elems t H (.inr rfl)) ?_
    intro x k
    refine ⟨some 575, _, Script.asked x k rfl, ?_⟩
    let digit := (x.own 0).loaded 4 (k.num 0)
    let residual := (x.own 1).loaded 4 (k.num 1)
    let shifted := AluOp.apply (.shl 32) [digit,24-8*d]
    let patch := AluOp.apply (.or 32) [shifted,p]
    have keep : Scan.Preserves b b := fun _ _ => rfl
    have read := (keep.put (r := 413) (by decide) digit).put (r := 414) (by decide) residual
    have saved := (read.put (r := 415) (by decide) shifted).put (r := 416) (by decide) patch
    refine Go.alu (pc := 576) (ns := [digit,24-8*d]) (w := shifted) h rfl rfl ?_ rfl rfl rfl ?_
    · change vals 0 ((414,residual)::(413,digit)::b) _ = _
      simp [vals, opd, List.lookup_cons, shift]
    refine Go.alu (pc := 577) (ns := [shifted,p]) (w := patch) h rfl rfl ?_ rfl rfl rfl ?_
    · change vals 0 ((415,shifted)::(414,residual)::(413,digit)::b) _ = _
      simp [vals, opd, List.lookup_cons, pivot]
    exact Action.store (pc := 578) (vs := [patch,residual]) h rfl rfl rfl rfl
      (pair_elems t H (.inl rfl)) Script.puts (saved.go hb more)
  · rename_i rest
    exact Go.taken (pc := 574) h rfl rfl other (ind_ne.mpr rest) (more.mono (by omega))

private theorem init_go (H : History S) (hb : Scan.Inputs t b)
    (other : b.lookup 374 = some (ind (t.2.2.val ≠ 0)))
    (value : b.lookup 312 = some rank) (more : Walk n Site.fallback m b tail) :
    Walk (n+3) 557 m b (init t rank tail) := by
  have h := H.ofText t
  unfold init
  split
  · rename_i first
    have keep : Scan.Preserves b b := fun _ _ => rfl
    refine Go.past (pc := 557) h rfl rfl other (ind_zero (not_not.mpr first)) ?_
    refine Go.alu (pc := 558) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    exact Action.store (pc := 559) (vs := [0,rank]) h rfl rfl rfl
      (by simp [vals, opd, List.lookup_cons, value]) (pair_elems t H (.inr rfl))
      Script.puts ((keep.put (r := 405) (by decide) 0).go hb more)
  · rename_i rest
    exact Go.taken (pc := 557) h rfl rfl other (ind_ne.mpr rest) (more.mono (by omega))

private theorem resume {pc v : Nat} (hb : Scan.Inputs t b)
    (more : Walk n pc m ((305,u+1)::(304,d+1)::b) tail) :
    Walk n pc m ((305,u+1)::(417,v)::(304,d+1)::b) tail := by
  intro s hs
  refine more s ⟨hs.pc, hs.mt, ?_, hs.rest⟩
  intro x y hv
  have ne : 417 ≠ x := by
    rintro rfl
    have := hb.keep 417 y hv
    omega
  apply hs.kn
  rw [List.lookup_cons, Scan.away ne]
  rw [List.lookup_cons] at hv
  exact hv

private theorem advance_go (H : History S) (hb : Scan.Inputs t b)
    (hd : d < 4) (hu : u+1 < 2^32)
    (digit : b.lookup 304 = some d) (number : b.lookup 305 = some u)
    (more : Walk n (if d+1 = 4 then 584 else 369) m ((305,u+1)::(304,d+1)::b) tail) :
    Walk (n+4) 580 m b tail := by
  have h := H.ofText t
  let next := ind (d+1 ≠ 4)
  refine Go.alu (pc := 580) (ns := [d,1]) (w := d+1) h rfl rfl
    (by simp [vals, opd, digit]) rfl rfl (by rw [a_add]; omega) ?_
  refine Go.alu (pc := 581) (ns := [d+1,4]) (w := next) h rfl rfl rfl rfl rfl ?_ ?_
  · rw [setp_s32 (by omega) (by decide)]
    simp [Cmp.test, next, ind]
    split_ifs <;> omega
  refine Go.alu (pc := 582) (ns := [u,1]) (w := u+1) h rfl rfl
    (by simp [vals, opd, List.lookup_cons, number]) rfl rfl (by rw [a_add]; omega) ?_
  split at more
  · rename_i last
    exact Go.past (pc := 583) h rfl rfl (w := next) rfl
      (ind_zero (not_not.mpr last)) (resume hb more)
  · rename_i again
    exact Go.taken (pc := 583) h rfl rfl (w := next) rfl (ind_ne.mpr again) (resume hb more)

/-- The only live updates are the iteration number and the meeting count. -/
theorem go (H : History S) (hb : Scan.Inputs t b)
    (hd : d < 4) (hu : u+1 < 2^32)
    (other : b.lookup 374 = some (ind (t.2.2.val ≠ 0)))
    (digit : b.lookup 304 = some d) (number : b.lookup 305 = some u)
    (shift : b.lookup 310 = some (24-8*d)) (pivot : b.lookup 311 = some p)
    (value : b.lookup 312 = some rank)
    (more : Walk (n+1) (if d+1 = 4 then 584 else 369) (m+3)
      ((305,u+1)::(304,d+1)::b) tail) :
    Walk (n+28) 557 m b (script t d p rank tail) := by
  have next := advance_go H hb hd hu digit number more
  have bar3 := Bar.go (pc := Site.prefixReady) (m := m+2) (n := n+4) H rfl rfl next
  have patch := lead_go H hb other shift pivot bar3
  have bar2 := Bar.go (pc := Site.voted) (m := m+1) (n := n+10) H rfl rfl patch
  have election := vote_go H hb value bar2
  have bar1 := Bar.go (pc := Site.fallback) (m := m) (n := n+23) H rfl rfl election
  exact init_go H hb other value bar1

end Lachesis.TopkMask.Radix.Election
#print axioms Lachesis.TopkMask.Radix.Election.go
