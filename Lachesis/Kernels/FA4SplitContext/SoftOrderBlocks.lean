import Kernels.FA4SplitContext.SoftOrderRoute
import Kernels.FA4SplitContext.CorrHandshake

/-! # The instructions which can disturb a score group
A PV issue consumes one strip of eight packed cells. Its issue tag
identifies the group, and its first operand identifies the strip. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Prepare Tile Matrix Progress
open Tile.Loader (NoCopy Quiet)
open Dispatch (Location Record)
variable {x u i j k o m n v pc st : Nat} {hi ac : Bool} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {a b : Progress}

theorem Passage.before (p : Passage x u hi a xs b) (no : NoCopy y) :
    Passage x u hi a (y::xs) b :=
  Passage.append (xs:=[y]) (.keep (by rintro ⟨_,_,h⟩; cases no h)
    (by rintro ⟨_,_,h,_,nz⟩; exact (nz (no h)).elim)) p

theorem Passage.quiet (q : Quiet xs) : Passage x u hi a xs a := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih =>
    obtain ⟨h,t⟩ := Quiet.cons.mp q
    exact (ih t).before h

theorem Passage.select (p : Passage x u hi a [y] b) : Passage x u hi a (only e e.lane y) b := by
  rw [only,if_pos rfl]; exact p

private theorem no_mul : ¬Uses x u hi (Matrix.signal pc x o) := by
  rintro ⟨_,_,⟨_,rfl⟩,h|⟨h,_⟩,_⟩ <;> cases h

theorem Passage.finish : Passage x u hi a (Matrix.give e e.lane pc x o) shut :=
  ((Passage.close no_mul).select).before NoCopy.meeting

theorem Passage.pass (ne : o≠96+8*u) :
    Passage x u hi a (Matrix.give e e.lane pc x o) a := by
  refine (Passage.select (.keep ?_ (fun h => (no_mul h).elim))).before NoCopy.meeting
  rintro ⟨_,_,_,eq⟩
  have cur := congrArg (fun r : Record => ((r.unit[0]?).bind (·[0]?)).map Access.fp) eq
  change some (shared x (96+8*u) 8) = some (shared x o 8) at cur
  exact ne (Corr.Fix.shared_offset (Option.some.inj cur)).symm

theorem Passage.score (ok : v=u → a=cleared) :
    Passage x u hi a [Matrix.score pc x v st i] a := by
  refine .keep ?_ ?_
  · rintro ⟨_,_,_,_,_,_,bad⟩
    cases bad
  rintro ⟨_,_,⟨_,_,_,_,rfl⟩,hit|⟨hit,_⟩,_⟩
  · change some [(Ev.issue (.mma (64*v) (128,64) false) : Ev Location)] =
      some [.issue (.mma (64*u) (128,64) false)] at hit
    simp at hit
    exact ok (by omega)
  simp [Mma.issue,Matrix.op] at hit

theorem Passage.dots (ok : v=u → a=cleared) :
    Passage x u hi a (Matrix.scores e e.lane pc x v st) a := by
  unfold Matrix.scores
  refine Passage.before (Passage.before ?_ NoCopy.fence) NoCopy.meeting
  unfold products
  generalize List.range' 0 12=ks
  induction ks with
  | nil => exact .nil
  | cons i _ ih => exact (Passage.score ok).select.append ih

theorem Passage.sum (ok : v=u → (hi=true → 2 ≤ i) → a=cleared) :
    Passage x u hi a [Matrix.sum pc x v st i ac] a := by
  refine .keep ?_ ?_
  · rintro ⟨_,_,_,_,_,_,bad⟩
    cases bad
  rintro ⟨_,_,⟨_,_,_,_,rfl⟩,hit|⟨hit,d,_,hd,_,_,ls⟩,_⟩
  · simp [Mma.issue,Matrix.op] at hit
  change some [(Ev.issue (.mma (128+128*v) (128,128) false) : Ev Location)] =
      some [.issue (.mma (128+128*u) (128,128) false)] at hit
  simp at hit
  have eq : v=u := by omega
  subst v
  have off := congrArg (fun us : List (List (Access Location Nat .unit)) =>
      (((us[0]?).bind (·[0]?)).bind fun b => b.fp[0]?)) ls
  change some (some 1,Loc.cell x 0 (32+64*u+8*i+0)) =
    some (some 1,Loc.cell x 0 (32+64*u+8*d+0)) at off
  simp at off
  exact ok rfl (by intro yes;have := hd yes;omega)

theorem Passage.other (ne : v≠u) :
    Passage x u hi a (Matrix.sums e e.lane pc x v st k j) a := by
  have pair : ∀ {pc i ac}, Passage x u hi a
      (only e e.lane (Matrix.sum pc x v st i ac)) a :=
    (Passage.sum fun eq => (ne eq).elim).select
  exact (((((pair.append pair).append
    (.quiet (Quiet.cons.mpr ⟨.wait,Quiet.cons.mpr ⟨.fence,Quiet.nil⟩⟩))).append pair).append
      pair).before .fence).before .meeting

def first (hi : Bool) := if hi then shut else gotWait

theorem Passage.sums :
    Passage x u hi (first hi) (Matrix.sums e e.lane pc x u st k j) cleared := by
  cases hi with
  | false =>
    have done : ∀ {pc i ac}, Passage x u false cleared
        (only e e.lane (Matrix.sum pc x u st i ac)) cleared :=
      (Passage.sum fun _ _ => rfl).select
    refine Passage.before (.append (xs:=[fenceAt (pc+7) .tcAfter]) .fence ?_) NoCopy.meeting
    exact ((((done.append done).append
      (.quiet (Quiet.cons.mpr ⟨.wait,Quiet.cons.mpr ⟨.fence,Quiet.nil⟩⟩))).append done).append done)
  | true =>
    have done : ∀ {pc i ac}, Passage x u true cleared
        (only e e.lane (Matrix.sum pc x u st i ac)) cleared :=
      (Passage.sum fun _ _ => rfl).select
    refine Passage.before (Passage.before ?_ NoCopy.fence) NoCopy.meeting
    have before (i : Nat) (lt : i<2) : ∀ {pc ac}, Passage x u true shut
        (only e e.lane (Matrix.sum pc x u st i ac)) shut :=
      (Passage.sum fun _ h => (lt.not_ge (h rfl)).elim).select
    exact (((((before 0 (by decide)).append (before 1 (by decide))).append
      (Passage.append (xs:=[_]) .wait .fence)).append done).append done)

end Lachesis.FA4SplitContext.Soft.Order.Route
