import Proofs.Snapshot.Fp8Gemm.Ends.Passing
import Proofs.Snapshot.Fp8Gemm.Cells.Order

/-! # Every payment at a ring's word comes before a wait of the word's CTA

In a complete run each payment is asked for: a commit to the epilogue by that visit's wait, a returned accumulator by
the wait four visits on, or by one of the four after the last, a farewell by the other CTA's wait before its free, and
a loaded or announced tile by the multiply that uses it. -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Reader Iterations Prologue Accum

set_option maxRecDepth 64000

section
set_option maxHeartbeats 4000000
theorem ways : intact 1025 1071 [] program.body ∧ intact 1025 1072 [] program.body := ⟨by by_reduction,by by_reduction⟩
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} (D : Done v)
  {u : Fin ℓ.nctas} {x y : Actor} {j k m n p : Nat} {t : Thread ℓ} {e q : E} {d : Client} {win : Nat → Nat → Fin 32}
  {r : Fin 4} {s : Fin 4}
local notation "T" => place h u

include D

theorem Done.even (role : View.assigned (T x) d) (role' : View.assigned (T y) .loader ∨ View.assigned (T y) .mma ∨ View.assigned (T y) .output)
    (some : runs (T x) ≠ []) : (v.book (T x)).last = (v.book (T y)).last := by
  refine D.last (role.reader) ?_ some
  rcases role' with r|r|r <;> exact r.reader

theorem Done.ring (team : Team v u win) {w : Accum.Word} (post : (Accum.ledger v u win).Post w n y e) (some : runs t ≠ [])
    (same : InCluster ℓ u t) : Seen G (ℓ.clusters.cta u w.rank) e := by
  have some' := D.peers same some
  have M := Accum.matched team
  cases w with
  | full r s =>
    have role : View.assigned (T ((r,4),0)) .output := role_output le_rfl
    have bound : Accum.turn s n ≤ (v.book (T ((r,4),0))).last := by
      have hy : y.1 = (Inputs.lead (Inputs.group r),0) := congrArg Prod.fst (Finset.mem_singleton.mp post.1)
      cases post.2 with
      | full at_ zero _ => exact at_.bound.trans (D.even (role_mma zero) (.inr (.inr role)) (some' _)).le
    obtain ⟨k,live,at_⟩ := D.crossed role (some' _) bound (crosses_wait role bound) (by decide)
    exact D.heard M post live (full_poll role at_).query (fun _ pos => .full (x := ((r,4),0)) rfl le_rfl at_ pos) (Nat.lt_succ_self _)
  | empty p s =>
    let x : Actor := ((Inputs.lead p,0),0)
    have role : View.assigned (T x) .mma := role_mma rfl
    have bound : Accum.turn s n ≤ (v.book (T x)).last := by
      cases post.2 with
      | empty at_ high _ => exact at_.bound.trans (D.even (role_output high) (.inr (.inl role)) (some' _)).le
    obtain ⟨work,_⟩ := worker team (x := x) rfl
    obtain ⟨k,live,at_⟩ : ∃ k < (runs (T x)).length, Accum.Before v (T x) (Accum.turn s (n+1)) k := by
      rcases Nat.lt_or_ge (v.book (T x)).last (Accum.turn s (n+1)) with past|inside
      swap
      · obtain ⟨k,live,at_⟩ := D.crossed role (some' _) inside (crosses_empty work inside) (by decide)
        exact ⟨k,live,.inl at_⟩
      obtain ⟨m,small,eq⟩ : ∃ m < 4, Accum.turn s (n+1) = (v.book (T x)).last+1+m :=
        ⟨Accum.turn s (n+1)-((v.book (T x)).last+1),by unfold Accum.turn at *; omega,by omega⟩
      obtain ⟨j,_,lj,pj⟩ := D.pass (some' _) (D.closed role (some' _)) (D.left role (some' _)) ways.2 (by decide)
      have lead : ℓ.clusters.rank (T x).1 % 2 = 0 := by rw [Gemm.place_rank]; simp [x,Inputs.lead]
      obtain ⟨k,before,en,_⟩ := (Cells.leading_follows (v := v) lead).entered (by rw [v.start]; rfl) (D.real _)
        (List.all_eq_true.mp Cells.tail_paths m (List.mem_range.mpr small)) lj
        (by simp only [Region.span,pj,Cells.tail]; simp; omega)
      exact ⟨k,before.trans lj,.inr ⟨⟨m,small⟩,eq,(before.trans lj).le,by simpa [Region.span,Cells.tail] using en⟩⟩
    have start : v.entry (T x) ≤ k := by
      rcases at_ with at_|⟨m,_,_,pc⟩
      · exact (v.lower _ _).trans at_.lo
      have ok := D.real (T x) (List.getElem?_eq_getElem live)
      obtain ⟨_,_,_,_,_,site,_⟩ := poll_sites m
      obtain ⟨_,_,_,row⟩ := Cells.waits (Flow.took (by rw [pc]; exact site) rfl ok.fault ok)
      exact begun (st := 1) (jj := 0) (by rw [ownAt,List.getElem?_eq_getElem live,Option.bind_some,row]; rfl) (by omega) (by omega)
    exact D.heard M post live (before_poll team rfl at_ start).query (fun _ pos => .empty rfl at_ pos) (Nat.lt_succ_self _)
  | close r =>
    have role : View.assigned (T ((r,0),0)) .mma := role_mma rfl
    obtain ⟨k,_,live,pc⟩ := D.pass (some' _) (D.closed role (some' _)) (D.left role (some' _)) ways.1 (by decide)
    obtain rfl : n = 0 := by cases post.2; rfl
    exact D.heard M post live (close_poll live.le pc).query (fun _ pos => .close (x := ((r,0),0)) rfl live.le pc pos) Nat.one_pos

end Lachesis.Gemm.Ends
