import Proofs.Snapshot.Fp8Gemm.Halt.Cluster
import Proofs.Snapshot.Shared.Project.Cross

/-! # Advance the cluster to a common program point -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {i j m : Nat}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "T" => place h u

theorem whole (h : Host ℓ program a b c) : ℓ.nthreads % 32 = 0 := by
  rw [threads h]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem plain : ∀ g a b, (g, Instr.cpFenceProxy a b) ∉ program.body := by
  have test : program.body.all (fun (_,i) => !(i matches .cpFenceProxy ..)) := by by_reduction
  intro g a b hit
  cases List.all_eq_true.mp test _ hit

theorem cross {p : Nat} (len : p < program.body.length)
    (share : ∀ t : Thread ℓ, ∃ m q, Together v.run t.1 (t.2.val/32) p m q)
    (only : ∀ x, C.Waiting (T x) (f.stop x) →
      ((v.run (T x)).st (f.stop x)).pc < p → C.Joining (T x) (f.stop x)) :
    ∀ x, C.Reached (T x) (f.stop x) p := by
  have short (x) (miss : ¬C.Reached (T x) (f.stop x) p) :
      C.Joining (T x) (f.stop x) := by
    have earlier : ((C.tape (T x)).st (f.stop x)).pc < p :=
      lt_of_not_ge (fun ge => miss ⟨_,le_rfl,ge⟩)
    refine only x ((f.cursor x).why.resolve_right ?_) (by rwa [f.actual])
    rintro ⟨eq,exit⟩
    rw [eq] at earlier
    exact (List.getElem?_eq_none_iff.mp exit).not_gt (earlier.trans len)
  refine C.cross (whole h) plain (place h u) ?_ f.stop f.cursor short ?_
  · intro a t eq _
    exact place_covers h (u := u) (by rw [InCluster,eq]; exact local_to h u a)
  intro a b low high same warp
  obtain ⟨m,q,shared⟩ := share (T a)
  obtain ⟨i,ga⟩ := shared (T a) rfl rfl
  obtain ⟨j,gb⟩ := shared (T b) (congrArg Fin.val same) warp
  have lo := lt_of_not_ge (mt ((f.cursor a).next (f.actual _) ga len).mpr low)
  have hi := high.past (f.actual _) gb (f.cursor b)
  have eq := (gb.active ((f.cursor b).live (f.actual _) gb len hi)).2.word
  rw [f.actual] at eq
  exact ((short a low).lt (f.actual _) ga lo).trans_le
    (eq.symm.trans_le (Stall.mono hi (f.cursor b).bound))

end Lachesis.Gemm.Halt
