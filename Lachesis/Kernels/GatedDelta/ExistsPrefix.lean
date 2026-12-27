import Kernels.GatedDelta.ExistsLift

/-! # A serial prefix admitting reads of tensor maps

Only two properties of a unit have to persist to the next prefix. Each
read has a single byte width, and the destination locations of a write
are distinct. For a copy these can depend on the map read in this step.
-/

namespace Lachesis.GatedDelta.Serial

open Exist Lachesis.Real
open Realizable (Answers)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

def UnitFits (P : Prog Th Cta Clu L R) (r : StepOut L) : Prop :=
  (∀ a ∈ r.unit.flatten, a.op.reads → Uniform P a.fp) ∧
    ∀ a ∈ r.unit.flatten, a.op.writes → a.fp.Nodup

omit [DecidableEq Th] [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] in
theorem UnitFits.placed (geo : Basis P) {t : Th} {s z : TState R} {r : StepOut L}
    (v : Valid (P.env t) s r z) (nm : NamesPlaced r) : UnitFits P r :=
  ⟨(geo.widths _ _ _ _ v).2 nm,(geo.nodup _ _ _ _ v).2 nm⟩

structure Prefix (P : Prog Th Cta Clu L R) where
  fit : Basis P
  rs : Th → List (StepOut L)
  s : Th → TState R
  run : ∀ t, Run (P.env t) (P.env t).start (rs t) (s t)
  met : P.Met rs
  failed : ∀ t i j r, ownAt rs t i 0 j = some (.issue (.tryCancel r)) → P.answer r = some none
  called : ∀ t, ∀ r ∈ rs t, Ev.launchDependents false ∉ r.own.flatten
  key : Th → Nat → Nat → Nat → Nat
  mono : Mono rs key
  placed : ∀ t, ∀ r ∈ rs t, UnitFits P r

def nothing (fit : Basis P) : Prefix P where
  fit
  rs := fun _ => []
  s := fun t => (P.env t).start
  run := fun _ => rfl
  met := by simp [Prog.Met,ownAt]
  failed := by simp [ownAt]
  called := by simp
  key := fun _ _ _ _ => 0
  mono := fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl
  placed := fun _ _ h => nomatch h

reuse_serial Prefix.full, Prefix.Intact, Prefix.sound

/-- A rendezvous cannot copy a descriptor. An independent copy has one
destination and may read its descriptor from the current memory. -/
def PlacedAt {L R : Type} [DecidableEq R] (env : Env R L) (s : TState R) : Prop :=
  (∀ g a b, env.code[s.pc]? ≠ some (g,.cpFenceProxy a b)) ∧
  ∀ g dw sw dst src sz mb cm group,
    env.code[s.pc]? = some (g,.cpBulk dw sw dst src sz mb cm group) → cm = none

structure Cut (P : Prog Th Cta Clu L R) extends Prefix P where
  ok : Answers toPrefix.full
  intact : toPrefix.Intact
  next : ∀ t, PlacedAt (P.env t) (s t)
  clocks : ∀ t u, Warp P t u → (s t).clu = (s u).clu
  fresh : ∀ t μ n, μ.testBit (P.env t).lane → (s t).meets ≤ n → ∀ u i k j x, ownAt rs u i k j = some x →
    (P.env t).meet μ n ∈ x.fp → Budget ((P.env t).meet μ n) x
  memory : Mem L
  snapshot : Snapshot toPrefix.full toPrefix.rank (fun _ => True) memory
  credit : Exist.Cut.Credit P memory

reuse_serial Prefix.thread_matches, Prefix.unit_matches, Prefix.own_access

open Realizable (run_valid)

namespace Prefix

variable (p : Prefix P)

theorem proper {e : Node p.rs} (hw : p.full.Writes e) : (p.full.fp e).Nodup := by
  obtain ⟨n,hg⟩ := e
  cases n with
  | init l =>
    exact List.nodup_singleton _
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    obtain ⟨a,rfl⟩ := p.own_access (e := ⟨_,hg⟩) rfl hx (.inr hw)
    have hm := p.thread_matches (e := ⟨_,hg⟩) rfl hx
    simp only [ownAt,Option.bind_eq_some_iff] at hx
    obtain ⟨r,hr,row,hrow,hj⟩ := hx
    obtain ⟨_,_,hv⟩ := run_valid (p.run t) (List.mem_of_getElem? hr)
    have hmem : Ev.acc a ∈ r.own.flatten :=
      List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hrow,List.mem_of_getElem? hj⟩
    exact hm.proper ((p.fit.nodup _ _ _ _ hv).1 _ hmem) hw
  | unit t i u j =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hg
    simp only [unitAt,Option.bind_eq_some_iff] at ha
    obtain ⟨r,hr,bs,hbs,hj⟩ := ha
    have hm := p.unit_matches (e := ⟨_,hg⟩) rfl hr hbs hj
    exact hm.proper ((p.placed t r (List.mem_of_getElem? hr)).2 _
      (List.mem_flatten.mpr ⟨bs,List.mem_of_getElem? hbs,List.mem_of_getElem? hj⟩)) hw

theorem width {e : Node p.rs} (hr : p.full.Reads e) :
    ∃ k, ∀ l ∈ p.full.fp e, (p.full.space l).bits = k := by
  obtain ⟨n,hg⟩ := e
  cases n with
  | init l =>
    cases hr
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    obtain ⟨a,rfl⟩ := p.own_access (e := ⟨_,hg⟩) rfl hx (.inl hr)
    have hm := p.thread_matches (e := ⟨_,hg⟩) rfl hx
    simp only [ownAt,Option.bind_eq_some_iff] at hx
    obtain ⟨r,hrun,row,hrow,hj⟩ := hx
    obtain ⟨_,_,hv⟩ := run_valid (p.run t) (List.mem_of_getElem? hrun)
    have hmem : Ev.acc a ∈ r.own.flatten :=
      List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hrow,List.mem_of_getElem? hj⟩
    exact hm.width ((p.fit.widths _ _ _ _ hv).1 _ hmem) hr
  | unit t i u j =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hg
    simp only [unitAt,Option.bind_eq_some_iff] at ha
    obtain ⟨r,hrun,bs,hbs,hj⟩ := ha
    have hm := p.unit_matches (e := ⟨_,hg⟩) rfl hrun hbs hj
    exact hm.width ((p.placed t r (List.mem_of_getElem? hrun)).1 _
      (List.mem_flatten.mpr ⟨bs,List.mem_of_getElem? hbs,List.mem_of_getElem? hj⟩)) hr

end Prefix

reuse_serial Prefix.layout, Cut.gather, Cut.Named, Cut.slot

end Lachesis.GatedDelta.Serial
