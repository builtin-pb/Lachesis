import Proofs.Snapshot.Fp8Gemm.Iterations.Identify
import Proofs.Snapshot.Shared.Project.Issue

/-! # Positions of requests and releases in the paired consumer -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n i j k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "L" => List.length (runs t)

variable {win : Nat → Nat → Fin 32}
local notation "S" => Trace.st X k

namespace Worker

variable {m p q : Nat} {w : Worker v win t}

noncomputable def span (w : Worker v win t) := w.numbered.choose

theorem track (w : Worker v win t) :
    Track v t (fun k => marked ((X).st k).pc) (pass v win t) w.span :=
  w.numbered.choose_spec

structure At (w : Worker v win t) (p n k : Nat) : Prop extends
    Trace.Occurs (v.run t) (w.span n) p k where
  bound : n < ((v.book t).last+1)*count ℓ

theorem At.image (a : w.At p n k) : pass v win t n (w.span n) :=
  (Segments.row w.track n (Nat.zero_le n) a.bound).2.2.2

theorem At.index (a : w.At p n k) (b : w.At q m k) : n = m :=
  Segments.unique w.track ⟨Nat.zero_le _,a.bound⟩ ⟨Nat.zero_le _,b.bound⟩ a.live
    ⟨a.lo,a.hi⟩ ⟨b.lo,b.hi⟩

theorem At.unique (a : w.At 997 n k) (b : w.At 997 n j) : k = j :=
  a.image.release.unique a.toOccurs b.toOccurs

theorem visit (w : Worker v win t) (pos : v.entry t ≤ k) (live : k ≤ L) (eq : (S).pc = p)
    (on : marked p) : ∃ n, w.At p n k := by
  subst p
  obtain ⟨n,bnd,lo,hi⟩ := w.track.locate w.role pos live
    (show 853 ≤ (S).pc by unfold marked at on; omega)
    (show (S).pc ≤ 1024 by unfold marked at on; omega) on
  exact ⟨n,⟨lo,hi,live,rfl⟩,bnd⟩

theorem At.acquired (a : w.At 997 n k) :
    ∃ j < k, w.At 900 n j ∧
      Query (runs t) j (bytes t.1 (8*(n%8)) 8) ((n/8+1)%2 == 0) := by
  obtain ⟨j,lt,hit,query⟩ := a.image.acquired ⟨a.lo,a.hi⟩ a.live (by rw [a.pc]; decide)
  exact ⟨j,lt,⟨hit,a.bound⟩,query⟩

theorem At.before {e : E} (a : w.At 997 n k)
    (pos : v.name e = .unit t k m j) :
    ∃ q i, w.At 900 n i ∧ v.name q = .own t i 1 0 ∧ G.Before q e := by
  obtain ⟨i,lt,wait,hr⟩ := a.acquired
  have live := v.index.record (e:=e) (t:=t) (i:=k) (by rw [pos]; rfl)
  obtain ⟨q,atQ,order⟩ := v.index.wait_before (v.index.heldUnit X pos) live lt hr
  exact ⟨q,i,wait,atQ,order⟩

end Worker

end Mma

end Lachesis.Gemm.Iterations
