import Proofs.Kit.Barriers.Exchange.Words
import Proofs.Snapshot.Fp8Gemm.CLC.Observe

/-! # Agreement on the actual response of the multicast -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {l : Fin 32}
  {x : Actor} {n i j : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f : E} {s : Fin 2} {z : Member}
local notation "B" => fun x => v.book (place h u x)

theorem seen (scheduled : (ℓ.prog program).Scheduled runs)
    (p : reading v u x i e) : offered v u i ((B x).raw i) := by
  classical
  suffices aux : ∀ s n, i = turn s n → offered v u i ((B x).raw i) from
    aux (cell i) (i/2) (turn_index i).symm
  intro s n eq
  subst i
  obtain ⟨d,wd,rf⟩ := source v u p
  obtain ⟨z,packet⟩ := packet_of_deposit v u wd
  obtain ⟨f,raw,_,offer,_,_,out,_⟩ := packet.issued
  obtain ⟨val,load,read⟩ := load_event v u p
  have allowed := scheduled.1 _ _ _ _ offer
  change (clcAnswer ℓ.clusters raw).isSome = true at allowed
  have small : raw < 256^16 := by
    unfold clcAnswer at allowed
    dsimp only at allowed
    split at allowed
    · contradiction
    change raw < 2^128
    omega
  have writes : G.wv d = .num raw := by rw [Exec.wv,Exec.acc?,out]
  have reads : G.Reads e := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have len : (G.fp e).length = 16 := by rw [Exec.fp,read]; rfl
  have bytes : G.fp e = G.fp d := by rw [Exec.fp,Exec.fp,read,out]; rfl
  have value : G.rv e = val := by rw [Exec.rv,Exec.acc?,read]; rfl
  rw [← value] at load
  have actual := v.admitted.loaded_slice (off := 0) reads writes rf len (fun j l atL => by
    constructor
    · simpa only [Nat.zero_add,← bytes] using atL
    · have mem := List.mem_of_getElem? atL
      rw [Exec.fp,read] at mem
      rw [(v.at_byte mem).1]
      rfl) load
  simp only [Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt small] at actual
  rwa [actual]

end Lachesis.Gemm.CLC
