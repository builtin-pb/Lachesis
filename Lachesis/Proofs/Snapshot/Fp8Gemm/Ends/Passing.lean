import Proofs.Snapshot.Fp8Gemm.Ends.Answers
import Proofs.Snapshot.Fp8Gemm.Accum.Settled

/-! # What a worker of a complete run passes

Each lane of a role goes through every visit of its loop, leaves it, and crosses the lines after it on its way to the
exit. -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Reader CLC Accum Iterations

set_option maxRecDepth 64000

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} (D : Done v)
  {u : Fin ℓ.nctas} {x : Actor} {i j k p s : Nat} {t : Thread ℓ} {d : Client}
local notation "T" => place h u
include D

/-- After its last record a thread is past the code. -/
theorem Done.over (some : runs t ≠ []) : 1855 ≤ ((v.run t).st (runs t).length).pc := by
  have out : program.body[((v.run t).st (runs t).length).pc]? = Option.none := D.ran rfl some
  have size : program.body.length = 1855 := by by_reduction
  have := List.getElem?_eq_none_iff.mp out
  omega

/-- A thread that stands at `s` comes to line `p`, where every way from `s` leads to `p`. -/
theorem Done.pass (some : runs t ≠ []) (live : k ≤ (runs t).length) (pc : ((v.run t).st k).pc = s) (way : intact s p [] program.body)
    (low : p < 1855) : ∃ j, k ≤ j ∧ j < (runs t).length ∧ ((v.run t).st j).pc = p := by
  have ord := of_decide_eq_true (Bool.and_eq_true_iff.mp way).1
  obtain ⟨j,path,_⟩ := (v.run t).cross (i := k) way (fun _ => by rw [pc]; exact ⟨le_rfl,ord⟩)
  have last := D.over some
  have near : j < (runs t).length := by
    by_contra! far
    have := (path.bounds live far le_rfl).2
    omega
  exact ⟨j,path.le,near,path.endAt near.le⟩

/-- A worker has made all its visits and left its loop. -/
theorem Done.closed (role : View.assigned (T x) d) (some : runs (T x) ≠ []) :
    v.head (T x) ((v.book (T x)).last+1) ≤ (runs (T x)).length := by
  have enter := D.enters some
  have seen := D.reads (role.reader) some
  have low := (v.answer_span _ role le_rfl enter).1
  obtain ⟨q,eq,atQ,_,before⟩ := v.boundary _ role le_rfl enter
  have last := D.over some
  have small : (Reader.sites d).branch < 1855 := by cases d <;> decide
  by_contra! far
  have : v.head (T x) (v.book (T x)).last ≤ (runs (T x)).length := by
    unfold Journal.ack Journal.release at seen; omega
  rcases (show (runs (T x)).length ≤ q by omega).eq_or_lt with same|lt
  · have := atQ same.symm.le
    rw [← same] at this; omega
  have := before _ this lt le_rfl
  omega

/-- It left the loop at its last line's successor. -/
theorem Done.left (role : View.assigned (T x) d) (some : runs (T x) ≠ []) :
    ((v.run (T x)).st (v.head (T x) ((v.book (T x)).last+1))).pc = (Reader.sites d).branch+1 := by
  obtain ⟨_,s,_⟩ := v.turns _ role (D.enters some)
  exact s.visits.exit (D.closed role some)

/-- In every visit it passed each line that all ways through a visit cross. -/
theorem Done.crossed (role : View.assigned (T x) d) (some : runs (T x) ≠ []) (hi : i ≤ (v.book (T x)).last)
    (cross : v.Crosses (T x) d p i) (low : p < (Reader.sites d).branch) : ∃ k < (runs (T x)).length, v.At (T x) p i k :=
  cross.done role hi ((v.grows _).monotone (by omega) |>.trans (D.closed role some)) le_rfl low

/-- The query of a record that polls. -/
theorem Done.polled {o : Rd} {sc : Scope} {ls : List Loc} {b' : Bool} (live : k < (runs t).length) (ask : Polls (runs t) k o sc ls b') :
    ∃ q z, v.name q = .own t k 1 0 ∧ G.ev q = .own t (t,k) 1 (.acc ⟨ls,.read (.strong o sc) (.wait (.parity b')) z⟩) := by
  obtain ⟨_,z,row⟩ := ask (List.getElem?_eq_getElem live)
  obtain ⟨q,pos,hq⟩ := D.toWhole.event (t := t) (i := k) (k := 1) (m := 0) (by
    rw [ownAt,List.getElem?_eq_getElem live,Option.bind_some,row]; rfl)
  exact ⟨q,z,pos,hq⟩

end Lachesis.Gemm.Ends
