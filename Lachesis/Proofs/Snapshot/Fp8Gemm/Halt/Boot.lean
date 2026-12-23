import Proofs.Snapshot.Fp8Gemm.Halt.Rendezvous
import Proofs.Snapshot.Shared.Project.Round

/-! # No lane in a running cluster stops in initialization -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x y : Actor} {i j m : Nat}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "T" => place h u

open Prologue

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem first_part :
    372 < program.body.length ∧
    (program.body.take 371).all (fun x => warpOnly x.2) := by exact ⟨by decide +kernel,by by_reduction⟩

theorem startup (wait : C.Waiting (T x) (f.stop x))
    (early : ((v.run (T x)).st (f.stop x)).pc < 371) :
    C.Joining (T x) (f.stop x) := by
  rw [f.actual] at early
  have row := List.getElem?_eq_getElem (C.record wait)
  have step := (C.tape (T x)).step row
  obtain ⟨_,g,op,site,_⟩ := Warp.stepFacts step
  apply C.joining (whole h) wait row (Simple.valid site _ step)
  exact List.all_eq_true.mp first_part.2 _ (List.mem_of_getElem?
    ((List.getElem?_take_of_lt early).trans site))

theorem arranged (x : Actor) : C.Reached (T x) (f.stop x) 252 := by
  refine f.cross (p := 252) (lt_trans (by decide : 252 < 372) first_part.1) ?_ ?_ x
  · obtain ⟨win,winners⟩ := Warp.issued_winners v.issued v.met
    intro t
    obtain ⟨_,_,_,z⟩ := Prologue.round v (win := win) winners t
    exact ⟨_,_,z.allArrive⟩
  · intro y pause early
    exact f.startup pause (by omega)

include f in
theorem counted (x : Actor) :
    ∃ a, C.D a ∧ C.X.Arrival (((ℓ.prog program).env (T x)).round 0) a ∧
      C.X.thOf a = some (T x) := by
  obtain ⟨win,winners⟩ := Warp.issued_winners v.issued v.met
  obtain ⟨i,j,m,z⟩ := Prologue.round v (win := win) winners (T x)
  have lo : i+1 < f.stop x := (f.arranged x).past (f.actual _) z.next (f.cursor x)
  obtain ⟨value,ev⟩ := z.count (f.record lo)
  obtain ⟨a,pos⟩ := (f.cursor x).earlier lo ev
  have ha := Prog.ev_own C.index.atName pos ev
  exact ⟨a.1,a.2,⟨_,_,_,.strong (.relaxed,.relaxed) .cluster,value,ha⟩,by rw [Exec.thOf,ha]⟩

theorem at_round (wait : C.Waiting (T x) (f.stop x))
    (pc : ((v.run (T x)).st (f.stop x)).pc = 371) :
    C.Joining (T x) (f.stop x) := by
  obtain ⟨win,winners⟩ := Warp.issued_winners v.issued v.met
  obtain ⟨i,j,m,z⟩ := Prologue.round v (win := win) winners (T x)
  have len := C.record wait
  have same : f.stop x = j := by
    rcases lt_trichotomy (f.stop x) j with lt|eq|gt
    · exact False.elim ((z.acquire.before lt len.le).ne pc)
    · exact eq
    have := z.after.beyond after_wait gt len
    omega
  have clock := (z.acquire.active (same ▸ len)).2.round
  rw [← same,f.actual] at clock
  rw [f.actual] at pc
  refine C.round h.admits (whole h) wait (by rw [pc]; exact Prologue.wait) ?_
  rw [clock]
  intro t inC
  obtain ⟨y,rfl⟩ := place_covers h (u := u) (inC.trans (local_to h u x))
  have eq : ((ℓ.prog program).env (T x)).round (1/2) =
      ((ℓ.prog program).env (T y)).round 0 := by
    rw [Warp.env_round,Warp.env_round,place_home h u x (by decide),place_home h u y (by decide)]
  rw [eq]
  exact f.counted y

theorem published (x : Actor) : C.Reached (T x) (f.stop x) 372 := by
  refine f.cross first_part.1 ?_ ?_ x
  · obtain ⟨win,winners⟩ := Warp.issued_winners v.issued v.met
    intro t
    obtain ⟨_,_,_,z⟩ := Prologue.round v (win := win) winners t
    exact ⟨_,_,z.allLeave⟩
  intro y pause early
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ early) with lt|eq
  · exact f.startup pause lt
  exact f.at_round pause eq

end Lachesis.Gemm.Halt
