import Kernels.FA4Backward.Shuffle
import Kernels.FA4Backward.ReadOnly

/-! # Warp counters in the paired launch

The allocation instruction can access its meeting word again after
the ordinary rendezvous, including in the performing lane's last stage.
Constrain the instruction's range using MegaMoeEightGpus.foot. Allocation, free
and relinquish only evaluate the meeting map at the current full-mask
slot, so that map can be restricted to a singleton. MMA and parity
polling never evaluate it. -/

namespace Lachesis.Backward.Slots
open Front Setup MegaMoeEightGpus Warp

variable {a : KLaunch} {d : KDecoded} {t : Fin a.nctas × Fin a.nthreads}
    {s z : TState Reg} {r : StepOut Loc} {i : Instr Reg}
    {c w μ m : Nat} {g : Guard Reg} {u : Told} {v : Pick}
    {e : Env Reg Loc} {l : Loc}

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

def Named {L : Type} (l : L) (r : StepOut L) : Prop :=
  (∀ st ∈ r.own, ∀ b : Lachesis.Access L Empty .thread, .acc b ∈ st → l ∈ b.fp →
    ∃ o ins, MeetR r l o ins) ∧
  ∀ us ∈ r.unit, ∀ b ∈ us, l ∉ b.fp

private theorem singleton (t : Fin a.nctas × Fin a.nthreads) (slot : Loc) :
    Within { (a.prog d).env t with meet := fun _ _ => slot }
      (fun l => l ≠ .meet c w μ m ∨ l = slot) where
  locate := fun h => .inl ((locate_np t h).1 _ _ _ _)
  multi := by intro f h; cases h
  bar := by intro b; exact .inl (by change Loc.bar _ _ ≠ _; nofun)
  round := by intro k; exact .inl (by change Loc.cround _ _ ≠ _; nofun)
  meet := fun _ _ => .inr rfl
  alloc := by
    intro l h
    change (a.env d t.1 t.2).alloc = some l at h
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc h
    exact .inl nofun
  wg := by
    intro l h
    obtain rfl : l = .wg t.1 (t.2 / 128) := (Option.some.inj h).symm
    exact .inl nofun
  hand := by
    intro p hp
    change (if d.paired then some (pairOf a.clusters t.1) else none) = some p at hp
    split at hp <;> cases hp
    exact .inl (by simp [pairOf])
  peer := by
    intro p hp l l' h
    change (if d.paired then some (pairOf a.clusters t.1) else none) = some p at hp
    split at hp <;> cases hp
    cases l <;> try cases h
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl nofun

private theorem footprint (slot : Loc) (hc : ((a.prog d).env t).code[s.pc]? = some (g,i))
    (hg : g.eval ((a.prog d).env t) s = some true)
    (hs : Instr.step { (a.prog d).env t with meet := fun _ _ => slot } s u v i = some (r,z)) :
    AllIn (fun l => l ≠ .meet c w μ m ∨ l = slot) r := by
  let e := { (a.prog d).env t with meet := fun _ _ => slot }
  apply foot (ev:=e) (s:=s) (z:=z) (singleton t slot)
  unfold Valid
  rw [show e.code[s.pc]? = _ from hc]
  refine ⟨u,v,?_⟩
  rw [step,show g.eval e s = _ from hg]
  exact hs

private theorem other (hc : ((a.prog d).env t).code[s.pc]? = some (g,i))
    (hg : g.eval ((a.prog d).env t) s = some true)
    (hs : Instr.step { (a.prog d).env t with meet := fun _ _ => .bar 0 0 } s u v i = some (r,z)) :
    Named (.meet c w μ m) r := by
  have h := footprint (c:=c) (w:=w) (μ:=μ) (m:=m) _ hc hg hs
  constructor
  · intro st hst b hb hl
    cases (h.2 st hst b hb _ hl).resolve_left (by simp)
  intro us hus b hb hl
  cases (h.1 us hus b hb _ hl).resolve_left (by simp)

private theorem issued {x rest after} (hm : i.mask = some (.imm full))
    (h : tcStep e s i x u v rest after = some (r,z)) :
    r.unit = [] ∧ ∃ o ins, MeetR r (e.meet full s.meets) o ins := by
  have step : ∃ rest, meetStep e s i x false u v rest (some s) (ArgOk x u.ins) = some (r,z) := by
    unfold tcStep at h
    split at h
    · obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨_,step⟩
    exact ⟨after,h⟩
  obtain ⟨_,step⟩ := step
  obtain ⟨_,rfl,_⟩ := meetStep_read step
  rw [maskAt_full hm]
  dsimp only
  split <;> exact ⟨rfl,_,_,0,0,rfl⟩

private theorem paired (hc : ((a.prog d).env t).code[s.pc]? = some (g,i))
    (hg : g.eval ((a.prog d).env t) s = some true)
    (hs : Instr.step { (a.prog d).env t with meet := fun _ _ => ((a.prog d).env t).meet full s.meets } s u v i = some (r,z))
    (hi : r.unit = [] ∧ ∃ o ins, MeetR r (((a.prog d).env t).meet full s.meets) o ins) :
    Named (.meet c w μ m) r := by
  have h := footprint (c:=c) (w:=w) (μ:=μ) (m:=m) _ hc hg hs
  refine ⟨?_,by rw [hi.1]; simp⟩
  intro st hst b hb hl
  rw [(h.2 st hst b hb _ hl).resolve_left (by simp)]
  exact hi.2

theorem outside (hc : ((a.prog d).env t).code[s.pc]? = some (g,i))
    (hg : g.eval ((a.prog d).env t) s = some true)
    (hs : Instr.step ((a.prog d).env t) s u v i = some (r,z))
    (hp : pairLine i ≠ false) (hi : ReadOnly.Kind i) : Named (.meet c w μ m) r := by
  cases i <;> try exact (hp rfl).elim
  case tcCp | multimem | spin | casSpin => simp [ReadOnly.Kind] at hi
  case mma | waitLoop => exact other (u:=u) (v:=v) hc hg hs
  all_goals
    apply paired (u:=u) (v:=v) hc hg hs
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hs
  case alloc =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, hs⟩ := hs
    exact issued (by rfl) hs
  case dealloc =>
    obtain ⟨_, -, _, -, _, -, _, -, hs⟩ := hs
    exact issued (by rfl) hs
  case relinquish =>
    obtain ⟨_, -, hs⟩ := hs
    exact issued (by rfl) hs

end Lachesis.Backward.Slots
#print axioms Lachesis.Backward.Slots.outside
