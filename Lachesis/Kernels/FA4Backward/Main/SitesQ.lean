import Kernels.FA4Backward.Main.Sites
import Kernels.FA4Backward.Main.ReduceExclude

/-! # Each dQ strip has one possible instruction ordinal -/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Reduction

set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {S : Launches} {D : Setup S} {t : S.Thread} {i s pc : Nat}

theorem arrival_basic : Basic D t (arrive4 t pc) := Basic.bar (bid:=⟨4,by decide⟩) (by decide)

theorem index_strip (hi : i < work D t) (hs : s < 8) :
    Index D t (strip D t i s) (· = .query i s) := by
  unfold strip issueActs writes4
  refine Index.right (Index.left (Index.gated ?_) ?_) (one_basic arrival_basic)
  · intro hw
    refine Index.right (Index.pick ?_) ?_
    · exact fun el => Index.one (.query hw el hi hs)
    exact cons_basic .commit (cons_basic .wait (one_basic .fence))
  have low (z : Nat) : 1024 ≤ offset t s z := by unfold offset source; omega
  exact cons_basic (.store4 (low 0)) (cons_basic (.store4 (low 1))
    (cons_basic .fence (one_basic arrival_basic)))

theorem index_iteration (hi : i < work D t) :
    Index D t (iteration D t i) (fun z => ∃ s < 8, z = .query i s) := by
  unfold iteration strips
  refine Index.left (Index.series (R:=fun s z => z = .query i s)
    (fun _ => index_strip hi) ?_) (append_basic ?_ ?_)
  · rintro _ _ _ rfl h
    exact (Site.query.inj h).2
  · unfold loadActs Issuer.waitAt Issuer.after
    exact cons_basic (.poll (by decide)) (cons_basic .fence
      (cons_basic .tcLoad (one_basic .tcLoad)))
  unfold retire release Issuer.after
  exact cons_basic .tcWait (cons_basic .fence
    (cons_basic .warpBarrier (cons_basic .fence (cons_basic .fence
      (picked_basic (one_basic (.signal (by decide))))))))

theorem index (D : Setup S) (t : S.Thread) : Index D t (program D t) (fun _ => True) := by
  rw [program_eq]
  refine Index.cons (Index.append ?_ ?_) .gate
  · unfold middle iterations
    refine Index.left (Index.right ?_ ?_) (cons_basic .broadcast (one_basic .broadcast))
    · refine Index.weaken (Index.series (R:=fun i z => ∃ s < 8, z = .query i s)
        (fun _ => index_iteration) ?_) (fun _ _ => trivial)
      rintro i j _ ⟨_,_,rfl⟩ ⟨_,_,eq⟩
      exact (Site.query.inj eq).1
    have pair : ∀ b ∈ [arrive4 t 3159,fixed (wait 0)], Basic D t b :=
      cons_basic arrival_basic (one_basic .wait)
    unfold trailer Main.gate
    split
    · exact cons_basic .wait pair
    exact pair
  intro a ha
  rcases List.mem_cons.mp ha with rfl|r
  · exact .gate
  obtain rfl := List.mem_singleton.mp r
  exact .basic .exit

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.index
