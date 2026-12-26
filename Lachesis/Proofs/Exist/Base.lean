import Proofs.Exist.Serial
import Proofs.Kit.Realizable.Admission
import Proofs.Kit.Realizable.Batch

/-!
# Serial prefixes

The rank orders issues, the work of their units and each stage of the
thread. The history at a cut also records which barrier counts are open
and which instances have yet to be touched.
-/

namespace Lachesis.Exist

open Lachesis.Real Exec List
open Realizable (Answers byRank closed)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

/-- A prefix retains the actual Run derivations, their endpoints and the
key of each issue or thread event. Caller chooses the response to try_cancel, and
takes each `launch_dependents` for its CTA's first (`Exec.LetsGo`). -/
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
  placed : ∀ t, ∀ r ∈ rs t, NamesPlaced r

namespace Prefix

variable (p : Prefix P)

noncomputable def rank (e : Node p.rs) := keyRank p.rs p.key (Fintype.equivFin Th) e.1
noncomputable def full := Real.X P p.rs p.rank

omit [DecidableEq Th] [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] in
theorem uncancelled {t : Th} {i : Nat} {c : Clu} : ¬P.Cancels p.rs t i c := by
  rintro ⟨r,j,h,hc⟩
  rw [p.failed _ _ _ _ h] at hc
  cases hc

omit [DecidableEq Th] [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] in
theorem runs : P.Runs p.rs :=
  ⟨fun t => ⟨_,p.run t⟩, p.met, fun t i j r h => by rw [p.failed _ _ _ _ h]; rfl, fun _ _ _ _ => rfl,
    fun _ _ _ h => (p.uncancelled h).elim⟩

theorem executes : P.Executes p.rs p.full :=
  Real.executes (fun t => closed (p.run t)) p.rank

theorem uncalled {e t r k} : p.full.ev e ≠ .own t r k (.launchDependents false) := by
  intro he
  obtain ⟨n,hg⟩ := e
  cases n with
  | init => cases he
  | own t' i k' j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    rw [show p.full.ev ⟨_,hg⟩ = _ from Real.ev_own hg hx] at he
    cases he
    obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨row,hk,hj⟩ := Option.bind_eq_some_iff.mp hx
    exact p.called _ r (List.mem_of_getElem? hr) (List.mem_flatten.mpr ⟨row,List.mem_of_getElem? hk,List.mem_of_getElem? hj⟩)
  | unit t' i u j =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hg
    rw [show p.full.ev ⟨_,hg⟩ = _ from Real.ev_unit hg hb] at he
    cases he

end Prefix

/-- The recorded pair comes from the highest-ranked write among the selected events. -/
def Snapshot {E : Type} (G : Exec (ids Th Cta Clu L) E)
    (ρ : E → Nat) (D : E → Prop) (M : Mem L) : Prop :=
  ∀ l, ∃ w, D w ∧ G.Writes w ∧ G.In w l ∧ (G.fp w, G.wv w) = M l ∧
    ∀ z, D z → G.Writes z → G.In z l → z = w ∨ ρ z < ρ w

def Cut.Credit (P : Prog Th Cta Clu L R) (M : Mem L) :=
  ∀ t b, ∃ s, (M ((P.env t).bar b)).2 = .bar s ∧ s.arrived % 32 = 0 ∧
    (s.arrived = 0 ∨ s.arrived < Realizable.Batch.target (P.env t).ctaSize s.form.1)

/-- An attempt to update a register budget leaves a word holding
an arrival count unchanged, even if given that word by mistake. -/
def Budget (l : L) (x : Ev L) :=
  ∃ a b c v, x = .acc ⟨[l],.rmw .weak (.wg a b c) none v⟩

/-- These are the three kinds of object whose state a serial prefix
will use in choosing the next collection of steps. -/
def Control (P : Prog Th Cta Clu L R) (l : L) : Prop :=
  (∃ t μ n, (P.env t).meet μ n = l) ∨ (∃ t b, (P.env t).bar b = l) ∨ Allocator P l

/-- No unit in the prefix has written to a control word. -/
def Prefix.Intact (p : Prefix P) : Prop :=
  ∀ t (i : Nat) (r : StepOut L), (p.rs t)[i]? = some r → ∀ b ∈ r.unit.flatten,
    b.op.writes → ∀ l ∈ b.fp, ¬Control P l

/-- No unit in an answered prefix overwrites a control word.
An invalid write would contradict safety. -/
def Protection (P : Prog Th Cta Clu L R) : Prop :=
  ∀ p : Prefix P, Answers p.full → p.Intact

/-- The whole records over which the maximum is taken. A successful
meeting advances every participant together, a cluster barrier's every
lane of the warp. No lane has yet reached the words of its later counts. At CTA words each
whole warp has contributed 32 or the phase has reset. -/
structure Cut (P : Prog Th Cta Clu L R) extends Prefix P where
  ok : Answers toPrefix.full
  intact : toPrefix.Intact
  next : ∀ t, PlacedAt (P.env t) (s t)
  clocks : ∀ t u, Warp P t u → (s t).clu = (s u).clu
  fresh : ∀ t μ n, μ.testBit (P.env t).lane → (s t).meets ≤ n → ∀ u i k j x, ownAt rs u i k j = some x →
    (P.env t).meet μ n ∈ x.fp → Budget ((P.env t).meet μ n) x
  memory : Mem L
  snapshot : Snapshot toPrefix.full toPrefix.rank (fun _ => True) memory
  credit : Cut.Credit P memory

namespace Prefix

variable (p : Prefix P)

/-- The embedding preserves the model's
events, including references to the issuer and any copy source. -/
theorem serial_on {E : Type} (ι : E → Node p.rs) (inj : Function.Injective ι)
    (event : ∀ e, Event.mapE ι ((Real.On P p.rs ι (p.rank ∘ ι)).ev e) = p.full.ev (ι e))
    (ok : Answers (Real.On P p.rs ι (p.rank ∘ ι))) :
    Gen.Seq (byRank (Real.On P p.rs ι (p.rank ∘ ι)) (p.rank ∘ ι)) (p.rank ∘ ι) := by
  let H := byRank (Real.On P p.rs ι (p.rank ∘ ι)) (p.rank ∘ ι)
  have map (e) : p.full.ev (ι e) = Event.mapE ι (H.ev e) := (event e).symm
  have hU : ∀ a b, UnitOrder H a b → (p.rank ∘ ι) a < (p.rank ∘ ι) b :=
    keyRank_units_of_map (P := P) (ι := ι) (ρ := p.rank) (σ := (Fintype.equivFin Th)) p.mono
      (fun t => closed (p.run t)) event rfl
  have zero (e) (h : H.IsInit e) : (p.rank ∘ ι) e = 0 := by
    obtain ⟨l,he⟩ := On.isInit (P := P) (ι := ι) (σ := p.rank ∘ ι) h
    rw [Function.comp_apply,he]
    rfl
  have ne : ∀ a b, H.Overlap a b → a ≠ b → (p.rank ∘ ι) a ≠ (p.rank ∘ ι) b := by
    rintro a b ⟨l,ha,hb⟩ hn
    have fp (e) : p.full.fp (ι e) = H.fp e := by
      rw [Exec.fp,map,Exec.fp]
      cases H.ev e <;> rfl
    unfold full at fp
    exact keyRank_ne (P := P) (ρ := p.rank) (Fintype.equivFin Th).injective _ _
      ⟨l,by rw [Exec.In,fp]; exact ha,by rw [Exec.In,fp]; exact hb⟩ (mt (@inj _ _) hn)
  refine ⟨ne,?_,fun a b ha ho hn => lt_of_le_of_ne (by rw [zero a ha]; exact Nat.zero_le _) (ne a b ho hn),
    fun a b h => keyRank_po p.mono _ _ (po_map (G := H) (ι := ι) (P := P) (ρ := p.rank) event rfl a b h),
    fun u i h => hU i u (.inl h), UnitOrder.dep hU (fun _ _ _ h => h.2.2.2.2.2.1),
    fun a z h => hU a z (.inr (.inr (.inr h))), fun x y h => hU x y (.inr (.inr (.inl h))),
    fun _ _ _ => Iff.rfl, ok.reads, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ok.waits⟩
  · intro a b ha hb hn he
    have own (e) (h : H.ScFence e) : ∃ t, thd (ι e).val = some t := by
      apply thd_some
      apply not_init (P := P) (ρ := p.rank) (e := ι e)
      obtain ⟨_,_,_,_,h⟩ := h
      rintro ⟨l,v,hv⟩
      change p.full.ev (ι e) = _ at hv
      rw [map,h] at hv
      cases hv
    obtain ⟨_,ht⟩ := own a ha
    obtain ⟨_,hu⟩ := own b hb
    exact hn (inj (Subtype.ext (keyRank_inj (κ := p.key) (Fintype.equivFin Th).injective (ι a).2 (ι b).2 ht hu he)))

theorem serial (ok : Answers p.full) : Gen.Seq (byRank p.full p.rank) p.rank :=
  p.serial_on id Function.injective_id (fun _ => mapE_id _) ok

theorem sound (ok : Answers p.full) : P.Runs p.rs ∧
    ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes p.rs G ∧ G.Admitted :=
  ⟨p.runs, _, byRank p.full p.rank, p.executes, Gen.admitted (G := byRank p.full p.rank) p.executes (p.serial ok)⟩

/-- After an answered prefix each thread's next line names its tensor map where the launch places one. -/
theorem _root_.Lachesis.Exist.PlacedMaps.placed (h : PlacedMaps P) (ok : Answers p.full) (t : Th) : PlacedAt (P.env t) (p.s t) := by
  obtain ⟨hr,_,_,hx,ha⟩ := p.sound ok
  exact h _ hr hx ha t _ (p.run t)

/-- In a program that is not undefined, a thread that has not exited has a step at an answered prefix. -/
theorem enabled (ok : Answers p.full) (hu : ¬P.Undefined) {t : Th} (live : ¬Exited (P.env t) (p.s t)) :
    ∃ r s', Valid (P.env t) (p.s t) r s' := by
  obtain ⟨hr,_,_,hx,ha⟩ := p.sound ok
  exact Realizable.enabled hu hr hx ha (p.run t) live fun _ _ => p.uncancelled

end Prefix

/-- The prefix in which no thread has a record. -/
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

omit [Inhabited Cta] [Inhabited Clu] in
theorem nothing_init {fit : Basis P} (w : Node (nothing fit).rs) : ∃ l, w = ⟨.init l,trivial⟩ := by
  obtain ⟨n,hn⟩ := w
  cases n with
  | init l => exact ⟨l,rfl⟩
  | own | unit => simp [Good,nothing,ownAt,unitAt] at hn

theorem nothing_answers (fit : Basis P) : Answers (nothing fit).full := by
  refine ⟨fun r y hy => ?_,fun r _ h => ?_⟩ <;> obtain ⟨l,rfl⟩ := nothing_init r
  · cases hy
  · exact (h ⟨l,_,rfl⟩).elim

def initial (fit : Basis P) (next : ∀ t, PlacedAt (P.env t) (P.env t).start) : Cut P := by
  refine ⟨nothing fit, nothing_answers fit, by simp [Prefix.Intact,nothing], next, fun _ _ _ => rfl, ?_,
    fun l => ([l],P.init l), ?_, fun t b => ⟨⟨[],0,(0,none),0⟩,(fit.barriers t b).1,rfl,.inl rfl⟩⟩
  · simp [nothing,ownAt]
  · intro l
    refine ⟨⟨.init l,trivial⟩,trivial,trivial,List.mem_singleton_self l,rfl,?_⟩
    intro z _ _ hl
    obtain ⟨k,rfl⟩ := nothing_init z
    obtain rfl := Real.fp_init (P := P) (ρ := (nothing fit).rank) hl
    exact .inl rfl

end Lachesis.Exist
