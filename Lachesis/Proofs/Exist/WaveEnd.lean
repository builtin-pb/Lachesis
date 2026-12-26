import Proofs.Exist.Wave
import Proofs.Exist.StopCut
import Proofs.Exist.Footprints

/-!
# Scan results for whole and stopped records

The same labelled scan works at any injective selection whose image is
exactly the performed events. Build the embedding of the old execution
by name and use the last-write invariant at both ends of the scan.
-/

namespace Lachesis.Exist

open Lachesis.Real
open Realizable (stable Answers)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P}

theorem Same.trans {T E F U : Type} [DecidableEq T]
    {G : Exec (ids T Cta Clu L) E} {H : Exec (ids T Cta Clu L) F}
    {K : Exec (ids T Cta Clu L) U} {e : E} {f : F} {u : U} (h : Same G H e f)
    (g : Same H K f u) : Same G K e u :=
  ⟨g.fp.trans h.fp,g.reads.trans h.reads,g.writes.trans h.writes,g.init.trans h.init,
    g.rv.trans h.rv,g.wv.trans h.wv,g.wait.trans h.wait⟩

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th] in
theorem Scan.member {M : Mem L} {xs : List (Effect L)} (h : Scan P.space M xs) {x : Effect L} (hx : x ∈ xs) :
    ∃ N, x.Ok P.space N := by
  induction xs generalizing M with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_,h.1⟩
    · exact ih h.2 hx

namespace Wave

variable (w : Wave a)

noncomputable def finalMem := (Timeline.events w.xs).foldl Effect.advance a.memory

theorem answers (scan : Scan P.space a.memory (Timeline.events w.xs))
    {E : Type} (ι : E → Node w.rs) (inj : Function.Injective ι)
    (all : ∀ e : Node w.rs, w.extended.done w.stop e ↔ ∃ z, ι z = e)
    (H : Exec (ids Th Cta Clu L) E)
    (sp : H.space = P.space) (rf : ∀ y z l, H.rf z l y ↔ Gen.Latest H (w.extended.rank ∘ ι) z l y)
    (map : ∀ e, (H.ev e).mapE ι = w.extended.full.ev (ι e)) :
    Answers H ∧ Snapshot H (w.extended.rank ∘ ι) (fun _ => True) w.finalMem := by
  have done (e) := (all (ι e)).mpr ⟨e,rfl⟩
  have liftable (e : Node a.rs) : ∃ z, ι z = w.lift e :=
    (all _).mp ((w.retain e.property).2.2.2 _)
  choose f hf using liftable
  let ρ := w.extended.rank ∘ ι
  have rename : ∀ z, Same H w.extended.full z (ι z) := same_of_rename map
  have same (e) : Same a.full H e (f e) := by
    have h := rename (f e)
    rw [hf] at h
    exact (w.same e).trans h.symm
  have ord (e g) : a.rank e < a.rank g ↔ ρ (f e) < ρ (f g) := by
    change _ ↔ w.extended.rank (ι (f e)) < w.extended.rank (ι (f g))
    rw [hf,hf]
    exact stable (σ := (Fintype.equivFin Th)) w.prefixes w.old e.property g.property
  have cover (e) (he : H.IsMemOp e) : e ∈ Set.range f ∨ ∃ x, w.Listed x ∧ (ι e).val = x.1 := by
    have hm : w.extended.full.IsMemOp (ι e) := he.imp (rename e).reads.mpr (rename e).writes.mpr
    rcases w.cover (ι e) (done e) hm with hh | h
    · exact .inl ⟨⟨_,hh⟩,inj (hf _)⟩
    · exact .inr h
  have past (e) (x) (hx : w.Listed x) : ρ (f e) < keyRank w.rs w.key (Fintype.equivFin Th) x.1 := by
    rw [show ρ (f e) = w.extended.rank (ι (f e)) from rfl,hf]
    exact w.past hx e
  have late (z) (hz : H.Writes z) (e) (hl : ρ z < ρ (f e)) : ∃ b, z = f b := by
    rcases cover z (.inr hz) with ⟨b,he⟩ | ⟨x,hx,he⟩
    · exact ⟨_,he.symm⟩
    · have eq : ρ z = keyRank w.rs w.key (Fintype.equivFin Th) x.1 :=
        congrArg (keyRank w.rs w.key (Fintype.equivFin Th)) he
      exact (lt_asymm hl ((past e x hx).trans_eq eq.symm)).elim
  have old := old_answer (G := a.full) (H := H) same sp ord late
    (fun z l y => rf y z l) (fun _ _ _ => Iff.rfl) a.ok
  obtain ⟨ys,eq,pw,mem⟩ := w.ordered
  unfold finalMem
  rw [← eq] at scan ⊢
  refine scan_answers (fun e => (ι e).val) (Subtype.val_injective.comp inj)
    (keyRank w.rs w.key (Fintype.equivFin Th)) (fun _ => rfl) rf sp (w.extended.layout sp rename)
    ys ?_ pw ?_ ?_ old (a.snapshot.embed same ord) scan
  · intro x hx
    obtain ⟨y,hd,he,hm⟩ := w.occurs ((mem _).mp hx)
    obtain ⟨e,rfl⟩ := (all _).mp hd
    exact ⟨e,he,(rename _).symm.matches hm⟩
  · intro e he
    rcases cover e he with h | ⟨x,hx,h⟩
    · exact .inl h
    · exact .inr ⟨_,(mem _).mpr hx,h⟩
  · rintro _ ⟨e,rfl⟩ x hx
    exact past e x ((mem _).mp hx)

theorem whole_answers (scan : Scan P.space a.memory (Timeline.events w.xs))
    (whole : w.Whole) :
    Answers w.extended.full ∧ Snapshot w.extended.full w.extended.rank (fun _ => True) w.finalMem :=
  w.answers scan id Function.injective_id
    (fun e => ⟨fun _ => ⟨_,rfl⟩,fun _ => w.done_all whole e⟩)
    w.extended.full rfl (fun _ _ _ => Iff.rfl) (fun _ => mapE_id _)

theorem part_answers (scan : Scan P.space a.memory (Timeline.events w.xs)) :
    Answers (w.extended.part w.stop) ∧ Snapshot (w.extended.part w.stop)
      (w.extended.rank ∘ Subtype.val) (fun _ => True) w.finalMem :=
  w.answers scan (Subtype.val : {e // w.extended.done w.stop e} → _) Subtype.val_injective
    (fun e => ⟨fun h => ⟨⟨e,h⟩,rfl⟩,fun ⟨z,h⟩ => h ▸ z.property⟩)
    _ rfl (fun _ _ _ => Iff.rfl) (w.extended.performs w.stop).1

end Wave

/-! ## Returning and waiting at the end of a wave

A returning wave can preserve the cut when participants agree on clocks
and every CTA word has the required credit. A nonreturning wave instead
uses only the latest writes of its performed stages. -/

/-- Retain the wave that gave the new prefix. Its destinations record
the chosen register states even for instructions without events. -/
def Grows (a : Cut P) : Prop :=
  ∃ w : Wave a, w.group.Nonempty ∧ Whole w.extended

/-- A wave of whole records from the cut holds one that says its line failed. -/
def Faults (a : Cut P) : Prop :=
  ∃ w : Wave a, Answers w.extended.full ∧ ∃ t, ∃ r ∈ w.rs t, r.fails = true

namespace Wave

variable (w : Wave a)

/-- A warp's lanes make their cluster arrivals and waits in step. A record
using a meeting word carries every launched lane its membermask names past
that meeting. -/
structure Clocks : Prop where
  sync : ∀ t u, Warp P t u → (w.state t).clu = (w.state u).clu
  mono : ∀ t, (a.s t).meets ≤ (w.state t).meets
  used : ∀ t ∈ w.group, ∀ x ∈ (w.recOf t).own.flatten, ∀ u μ n, (P.env u).meet μ n ∈ x.fp →
    ∀ v, Warp P v t → (a.mask t).testBit (P.env v).lane → (a.s t).meets < (w.state v).meets

/-- An offer in an old record lies below the old clock. Every new
offer belongs to a meeting which its lanes have just passed. -/
theorem fresh (geo : Basis P) (cl : w.Clocks)
    (t : Th) (μ n : Nat) (ht : μ.testBit (P.env t).lane) (hn : (w.state t).meets ≤ n)
    (u : Th) (i k j : Nat) (x : Ev L) (hx : ownAt w.rs u i k j = some x)
    (hl : (P.env t).meet μ n ∈ x.fp) : Budget ((P.env t).meet μ n) x := by
  rcases w.own_cases hx with ⟨_,old⟩ | ⟨_,hu,hm⟩
  · exact a.fresh t μ n ht ((cl.mono t).trans hn) _ _ _ _ _ old hl
  rcases (geo.address (w.on u hu).valid hm hl (geo.words.1 t μ n).1).1 t μ n rfl with he|b
  · obtain ⟨rfl,rfl,warp⟩ := (geo.meets _ _ _ _ _ _).mp he
    exact (not_lt_of_ge hn (cl.used _ hu x hm _ _ _ hl _ warp ht)).elim
  · exact b

theorem advance (geo : Basis P) (scan : Scan P.space a.memory (Timeline.events w.xs))
    (whole : w.Whole) (cl : w.Clocks) (credit : w.extended.Intact → Cut.Credit P w.finalMem) :
    Exist.Whole w.extended := by
  obtain ⟨ok,snap⟩ := w.whole_answers scan whole
  exact ⟨ok,fun intact next => ⟨⟨w.extended,ok,intact,next,
    cl.sync,w.fresh geo cl,w.finalMem,snap,credit intact⟩,rfl⟩⟩

theorem longer (nonempty : w.group.Nonempty) :
    ∃ t, (a.rs t).length < (w.rs t).length := by
  obtain ⟨t,ht⟩ := nonempty
  exact ⟨t,by simp [rs,ht]⟩

end Wave

end Lachesis.Exist
