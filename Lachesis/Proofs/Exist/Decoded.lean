import Proofs.Exist.Theorem
import Proofs.Exist.Cluster.Record

/-!
# Fitness of a decoded launch

The launch supplies the lanes, words and initial values. Decoding
gives the properties of addresses and retry loops used below. The
grid may tile with clusters of any size.
-/

namespace Lachesis.Exist

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded}

namespace Decoded

private theorem data {l : Loc} {w : Win} (h : Realizable.Layout.Data w l) :
    d.V.spaceOf l ≠ .res ∧ (d.V.spaceOf l = .tmem ↔ w = .sp .tmem) := by
  unfold Realizable.Layout.Data at h
  split at h
  · rename_i e
    obtain ⟨_,_,_,rfl⟩ := h
    simp [Vars.spaceOf,e]
  · rename_i ne
    obtain ⟨_,h⟩ := h
    cases l <;> simp only [Loc.ByteAt] at h
    case heap => simp [Vars.spaceOf,ne]
    case byte v u b =>
      cases u with
      | none => simp only [Vars.spaceOf]; split <;> simp [ne]
      | some p => obtain ⟨_,q⟩ := p; cases q <;> simp [Vars.spaceOf,ne]

private theorem uniform {fp : List Loc} (h : Realizable.Single.DataFp fp) :
    Uniform (ℓ.prog d) fp := by
  obtain ⟨w,hw⟩ := h
  exact ⟨_,fun l hl => (hw _ hl).width d⟩

private theorem widths {r slot} {nomap : Prop}
    (own : ∀ x ∈ r.own.flatten, Realizable.ProperRecord.Own slot x)
    (proper : nomap → Realizable.Single.Writes (Realizable.ProperRecord.Own slot) r) :
    (∀ a, Ev.acc a ∈ r.own.flatten → a.op.reads → Uniform (ℓ.prog d) a.fp) ∧
    (nomap → ∀ a ∈ r.unit.flatten, a.op.reads → Uniform (ℓ.prog d) a.fp) := by
  constructor
  · intro a ha _
    rcases own _ ha with h | ⟨l,eq,_⟩
    · exact uniform h.1
    · change a.fp = [l] at eq
      rw [eq]
      exact ⟨_,fun x hx => by rw [List.mem_singleton.mp hx]⟩
  · intro nm a ha _
    obtain ⟨bs,hbs,ha⟩ := List.mem_flatten.mp ha
    exact uniform ((proper nm).work bs hbs a ha).1

theorem pair {t : Th ℓ} {p : Pair Loc} (h : ((ℓ.prog d).env t).pair = some p) :
    d.paired ∧ p = pairOf (ℓ.clusters) t.1 := by
  change (if d.paired then some (pairOf (ℓ.clusters) t.1.val) else none) = some p at h
  split at h
  · exact ⟨by assumption,(Option.some.inj h).symm⟩
  · cases h

private theorem allocator {l} (h : Allocator (ℓ.prog d) l) : ∃ c n, l = .alloc c n :=
  h.elim fun _ => KLaunch.env_alloc

private theorem round {l} (h : Round (ℓ.prog d) l) : ∃ c n, l = .cround c n := by
  obtain ⟨t,n,rfl⟩ := h
  exact ⟨_,n,rfl⟩

private theorem words :
    (∀ t μ n, (ℓ.prog d).space (((ℓ.prog d).env t).meet μ n) = .res ∧
      ¬Round (ℓ.prog d) (((ℓ.prog d).env t).meet μ n)) ∧
    (∀ t b, (ℓ.prog d).space (((ℓ.prog d).env t).bar b) = .res ∧
      ¬Round (ℓ.prog d) (((ℓ.prog d).env t).bar b)) ∧
    ∀ l, Allocator (ℓ.prog d) l ∨ Round (ℓ.prog d) l → (ℓ.prog d).space l = .res := by
  refine ⟨fun t μ n => ⟨rfl,?_⟩,fun t b => ⟨rfl,?_⟩,?_⟩
  · intro h
    obtain ⟨_,_,e⟩ := round h
    cases e
  · intro h
    obtain ⟨_,_,e⟩ := round h
    cases e
  · intro l h
    rcases h.imp allocator round with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

private theorem cells (t : Th ℓ) {b k : Nat} (h : b + k ≤ allocUnits) :
    (((ℓ.prog d).env t).span (unitCols * b) tmemLanes (unitCols * k)).isSome := by
  change ((ℓ.env d t.1 t.2).span (32*b) 128 (32*k)).isSome
  change b + k ≤ 16 at h
  apply mapM_isSome
  intro x hx
  simp only [List.mem_flatMap,List.mem_range,List.mem_map] at hx
  obtain ⟨r,hr,n,hn,rfl⟩ := hx
  have h1 : tmemAt (32*b) r n / 65536 < 128 := by simp only [tmemAt,Nat.reducePow]; omega
  have h2 : tmemAt (32*b) r n % 65536 < 512 := by simp only [tmemAt,Nat.reducePow]; omega
  simp [KLaunch.env,threadEnv,KLaunch.locate,Vars.locateIn,tmemLane,tmemCol,tmemCols,h1,h2]

private theorem polls (read : Cluster.Read d)
    {t : Th ℓ} {g i} (h : (g,i) ∈ ((ℓ.prog d).env t).code) :
    PollLine (ℓ.prog d).space ((ℓ.prog d).env t) i := by
  have ok := read.body _ h
  change Realizable.Reader.Checked i at ok
  have bytes (w k) (hw : w ≠ .sp .tmem) :
      PollBytes (ℓ.prog d).space ((ℓ.prog d).env t) w k := by
    intro x fp hb l hl
    simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at hb
    obtain ⟨_,_,hb⟩ := hb
    obtain ⟨_,_,hi⟩ := Front.mapM_mem hb l hl
    exact fun he => hw ((data (d := d) (Realizable.Layout.locate (ℓ := ℓ) (d := d)
      (c := t.1) (t := t.2) (w := w) (al := 1) hi)).2.mp he)
  cases i <;> try trivial
  case waitLoop => exact bytes _ _ (by decide)
  case spin => exact ⟨bytes _ _ ok.1,ok.2⟩
  case casSpin =>
    obtain ⟨hw,hk⟩ := ok
    exact ⟨bytes _ _ hw,by omega⟩

end Decoded

/-- A literal count has the same value in every participating lane. -/
theorem counts_of_immediate
    (hi : d.body.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) :
    Counts (ℓ.prog d) := by
  intro t u j g b x w _ h s z rs us _ _ _ _ _ _ _ a a' ha ha'
  have lit := List.all_eq_true.mp hi _ (List.mem_of_getElem? h)
  cases x <;> try cases lit
  exact congrArg (· % 2 ^ 32) ((Option.some.inj ha).symm.trans (Option.some.inj ha'))

/-- A body whose CTA barriers are each a `.sync` or an `.arrive`. -/
theorem syncs_of_immediate
    (hi : d.body.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) :
    Syncs (ℓ.prog d) := by
  intro t g b n f h
  have lit := List.all_eq_true.mp hi _ h
  cases f <;> first | exact .inl rfl | exact .inr rfl | simp at lit

/-- **What a run is built on** (`Basis`), on any grid tiled by the launch's cluster shape, each cluster with an even number
of CTAs if a CTA needs a peer (both `KLaunch.Admits`). The remaining checks concern counts and map widths. -/
theorem basis_of_tiled (read : Cluster.Read d)
    (tiles : (ℓ.clusters).Tiles) (pairs : d.peers = true → Even (PTX.vol ℓ.cluster))
    (hc : Counts (ℓ.prog d)) (hs : Syncs (ℓ.prog d)) (hm : Realizable.Elements ℓ) :
    Basis (ℓ.prog d) := by
  have geo := Cluster.frame read tiles pairs hm
  have own (t : Th ℓ) (s r z) (hv : Valid ((ℓ.prog d).env t) s r z) :=
    Cluster.record_own read geo (t := t.2) t.1.isLt hv
  have record (t : Th ℓ) (s r z) (hv : Valid ((ℓ.prog d).env t) s r z) :=
    Cluster.record read geo (t := t.2) t.1.isLt hv
  refine {
    fails := .inl ⟨0,rfl⟩
    places := fun _ _ eq tid => Prod.ext (Fin.ext eq) (Fin.ext tid)
    launch := ℓ.prog_launch_of_tiles d tiles
    meets := ?_
    fresh := fun _ _ _ => rfl
    shared := ?_
    barriers := ?_
    counts := hc
    words := Decoded.words
    locate := ?_
    widths := fun _ _ _ _ hv => Decoded.widths (own _ _ _ _ hv) (record _ _ _ _ hv)
    nodup := ?_
    polls := fun _ _ _ h => Decoded.polls read h
    syncs := hs
    aligned := geo.polls read
    allocators := ?_
    cells := ?_
    pairs := ?_ }
  · intro t u μ ν n m
    change Loc.meet t.1 (t.2.val/32) μ n = Loc.meet u.1 (u.2.val/32) ν m ↔
      μ = ν ∧ n = m ∧ t.1.val = u.1.val ∧ t.2.val/32 = u.2.val/32
    rw [Loc.meet.injEq]
    exact ⟨fun h => ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩⟩
  · intro t u h
    have ct : t.1.val = u.1.val := h.1
    refine ⟨rfl,funext fun n => funext fun ins => ?_,?_,?_⟩
    · exact Realizable.Layout.matrix_tid (ℓ := ℓ) (d := d) (t := t.2) (u := u.2) n ins ct
    · simp only [KLaunch.prog,KLaunch.env,threadEnv,ct]
    · simp only [KLaunch.prog,KLaunch.env,threadEnv,ct]
  · exact fun t b => ⟨rfl,fun _ _ _ => rfl⟩
  · intro t w n l e
    have h := Decoded.data (d := d) (Realizable.Layout.locate (ℓ := ℓ) (d := d)
      (c := t.1) (t := t.2) (w := w) (al := 1) (n := n) e)
    exact ⟨h.1,h.2.mpr⟩
  · intro t s r z hv
    refine ⟨fun a he => (own _ _ _ _ hv _ he).proper,fun nm a ha => ?_⟩
    obtain ⟨bs,hbs,ha⟩ := List.mem_flatten.mp ha
    exact ((record _ _ _ _ hv nm).work bs hbs a ha).2
  · intro l h
    obtain ⟨c,n,rfl⟩ := Decoded.allocator h
    refine ⟨⟨_,rfl⟩,?_⟩
    intro h
    obtain ⟨_,_,e⟩ := Decoded.round h
    cases e
  · intro t _ _ _ _ b k h
    obtain ⟨cs,hs⟩ := Option.isSome_iff_exists.mp (Decoded.cells (d := d) t h)
    refine ⟨cs,hs,?_⟩
    intro p he
    obtain ⟨paired,rfl⟩ := Decoded.pair he
    obtain ⟨u,map,_⟩ := geo.peer paired t.1.isLt
    apply Front.mapM_isSome
    intro l hl
    obtain ⟨n,_,hn⟩ := Front.mapM_mem hs _ hl
    change (ℓ.locate d t.1 t.2 (.sp .tmem) 1 n) = some l at hn
    simp only [KLaunch.locate,Vars.locateIn] at hn
    split at hn
    · cases hn
      simp [pairOf,map]
    · cases hn
  · intro t p he
    obtain ⟨_,rfl⟩ := Decoded.pair he
    refine ⟨rfl,?_⟩
    intro v w n hit
    have h := Realizable.Layout.locate (ℓ := ℓ) (d := d) (c := v.1) (t := v.2)
      (w := w) (al := 1) (n := n) hit
    simp [Realizable.Layout.Data,Realizable.Cell,Realizable.Byte,pairOf] at h

/-- Fitness: every tile copy also reads a map the launch places. -/
theorem fit_of_tiled {text : String} (hd : decodeKernelText text = .ok d)
    (tiles : (ℓ.clusters).Tiles) (pairs : d.peers = true → Even (PTX.vol ℓ.cluster))
    (hc : Counts (ℓ.prog d)) (hs : Syncs (ℓ.prog d)) (hm : Realizable.Elements ℓ)
    (maps : PlacedMaps (ℓ.prog d)) :
    Fit (ℓ.prog d) :=
  { basis_of_tiled (.of_text hd) tiles pairs hc hs hm with maps }

/-- A one-CTA cluster of a kernel that needs no peer tiles any grid. -/
theorem fit_of_decoded {text : String} (hd : decodeKernelText text = .ok d)
    (h1 : ℓ.cluster = (1,1,1)) (hp : d.peers = false)
    (hc : Counts (ℓ.prog d)) (hs : Syncs (ℓ.prog d)) (hm : Realizable.Elements ℓ)
    (maps : PlacedMaps (ℓ.prog d)) :
    Fit (ℓ.prog d) :=
  fit_of_tiled hd (by simp [Clusters.Tiles,h1,Nat.mod_one]) (by simp [hp]) hc hs hm maps

#print axioms fit_of_tiled
#print axioms fit_of_decoded

end Lachesis.Exist
