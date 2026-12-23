import Proofs.Snapshot.Fp8Gemm.Iterations.Identify

/-! # A site is functional in both its visit number and its position -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n j k : Nat}

open Prologue
namespace Load

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

variable {win : Nat → Nat → Fin 32} {p : Part}

open Traffic
variable {d : Input}

namespace Worker
variable {w : Worker v win t} {site : Part → Nat} {m : Nat}

def At (w : Worker v win t) (site : Part → Nat) (n k : Nat) : Prop :=
  n < ((v.book t).last+1)*count ℓ ∧
    ∃ p, Image v win t p n (w.span n).first (w.span n).last ∧
      (v.run t).Occurs (w.span n) (site p) k

theorem At.index {other : Part → Nat} (a : w.At site n k) (b : w.At other m k) : n = m := by
  obtain ⟨lo,p,_,hk⟩ := a
  obtain ⟨hi,q,_,hm⟩ := b
  exact Segments.unique w.track ⟨Nat.zero_le _,lo⟩ ⟨Nat.zero_le _,hi⟩ hk.live
    ⟨hk.lo,hk.hi⟩ ⟨hm.lo,hm.hi⟩

theorem At.single (a : w.At site n k) (b : w.At site n j)
    (once : ∀ {p}, Image v win t p n (w.span n).first (w.span n).last →
      ∃ on, (X).Site (w.span n) (site p) on) : k = j := by
  obtain ⟨_,p,im,hk⟩ := a
  obtain ⟨_,q,im',hj⟩ := b
  obtain rfl := im.determines im' (hk.lo.trans hk.live)
  obtain ⟨_,ran⟩ := once im
  exact ran.unique hk hj

theorem At.copy (a : w.At (fun p => p.copy R d) n k)
    (b : w.At (fun p => p.copy R d) n j) : k = j :=
  a.single b fun im => ⟨_,im.send d⟩

theorem At.acquired (a : w.At site n k)
    (after : ∀ p, p.waitAt < site p) :
    ∃ j < k, w.At Part.waitAt n j ∧
      Query (runs t) j (bytes t.1 (64+8*(n%8)) 8) ((n/8)%2 == 0) := by
  obtain ⟨bound,p,im,hk⟩ := a
  obtain ⟨j,lt,hit,query⟩ := im.acquired ⟨hk.lo,hk.hi⟩ hk.live (hk.pc ▸ after p)
  exact ⟨j,lt,⟨bound,p,im,hit⟩,query⟩

end Worker

end Load

end Lachesis.Gemm.Iterations
