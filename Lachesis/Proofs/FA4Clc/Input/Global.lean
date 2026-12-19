import Proofs.Kit.Warp.Sites
import Proofs.FA4Clc.Contract
import Proofs.FA4.Staging.Data
import Proofs.Kit.ByLocation

/-!
# The values placed in the staging slots

Only the bytes actually reached by the tensor instructions have
to be disjoint. The input allocations may also contain O or LSE.
Every input byte is supplied by the launch, so the copy into a
shared slot is numeric before the shared reads are justified.
-/

namespace Lachesis.FA4Clc.Proof.Input

open Front
open FA4 (Thread Reaches mapAt seqQ lseAt)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {e x : E} {l : Loc}
  {m : Tmap} {r h b j n : Nat} (hc : Contract ℓ d)

include hc

theorem output (read : FA4.Staging.Input d G e) (hl : G.In e l)
    (hm : m ∈ mapAt ℓ d 8) (hn : Reaches m n) (ha : ℓ.allocLoc 1 n = some l) :
    False := by
  obtain ⟨i,hi,q,hq,a,hq',loc⟩ := read.reach _ hl
  obtain rfl := allocLoc_inj loc ha
  exact (hc.output _ hm).2 i hi q hq _ hn hq'

theorem lse (read : FA4.Staging.Input d G e) (hl : G.In e l)
    (hr : r < seqQ ℓ) (hh : h < heads ℓ) (hb : b < batches ℓ) (hj : j < 4)
    (ha : ℓ.allocLoc 1 (lseAt ℓ r h b + j) = some l) : False := by
  obtain ⟨i,hi,q,hq,a,hq',loc⟩ := read.reach _ hl
  obtain rfl := allocLoc_inj loc ha
  exact (hc.lse r hr h hh b hb).2.2 i (List.mem_append_left [8] hi) q hq j hj hq'

theorem supplied_at (read : FA4.Staging.Input d G e) (hl : G.In e l) :
    ∃ n, (ℓ.prog d).init l = .num n := by
  obtain ⟨idx,hidx,m,hm,n,hn,h₀⟩ := read.reach _ hl
  have hnum := hc.inputs idx hidx m hm n hn
  obtain ⟨k,b,rfl⟩ := read.heap hl
  simp only [FA4.Holds,h₀,Option.any_some,KLaunch.init,Loc.init] at hnum
  change ∃ n, ℓ.init d (.heap k b) = .num n
  simp only [KLaunch.init,Loc.init]
  split
  · exact ⟨_,rfl⟩
  next hh => rw [hh] at hnum; contradiction

variable (he : (ℓ.prog d).Executes runs G)
include he

theorem initial (read : FA4.Staging.Input d G e)
    (hl : G.In e l) (hi : G.IsInit x) (hx : G.In x l) : ∃ n, G.wv x = .num n := by
  obtain ⟨l',v,ev⟩ := hi
  simp only [Exec.In,Exec.fp,ev,List.mem_singleton] at hx
  subst l'
  rw [Exec.wv,ev,he.initial_value ev]
  exact supplied_at hc read hl

variable (ha : G.Admitted)
include ha

theorem reads_num (read : FA4.Staging.Input d G e)
    (hi : ∀ w l, G.Writes w → G.In w l → G.In e l → G.IsInit w) : ∃ n, G.rv e = .num n := by
  have notInit : ¬G.IsInit e := by
    obtain ⟨_,_,_,h⟩ := read.ev
    simp [Exec.IsInit,h]
  apply (ha.wf.rv_wf e read.read).number
  intro w l hw
  obtain ⟨hw',_,hwl,hel⟩ := ha.wf.rf_wf w l e hw
  obtain ⟨_,hnum⟩ := initial hc he read hel (hi w l hw' hwl hel) hwl
  rw [hnum]
  rfl

theorem read_only (hr : (ℓ.prog d).Runs runs) (coherent : ∀ e, ¬G.IsNc e) (read : FA4.Staging.Input d G e) (hl : G.In e l)
    (classify : ∀ {x}, ¬G.IsInit x → G.IsMemOp x → G.In x l → FA4.Staging.Input d G x) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  refine he.read_only ha coherent (supplied_at hc read hl) ?_ ?_
  · obtain ⟨k,b,rfl⟩ := read.heap hl
    rw [he.space]
    rintro (h|h) <;> cases h
  intro x hi hx
  have hm : G.IsMemOp x := by
    cases ev : G.ev x with
    | init => exact (hi ⟨_,_,ev⟩).elim
    | unit i a =>
      obtain ⟨_,op⟩ := a
      cases op <;> simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,ev,Op.reads,Op.writes]
    | own t r k y =>
      cases y with
      | acc a =>
        obtain ⟨_,op⟩ := a
        cases op <;> simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,ev,Op.mapR,Op.reads,Op.writes]
      | meet m o ins =>
        obtain ⟨_,_,_,_,atN,slot⟩ := he.upTo.own_at ev
        obtain ⟨_,_,hv⟩ := Warp.valid_at (hr.1 t).choose_spec atN
        obtain ⟨_,_,_,_,step⟩ := Warp.stepFacts hv
        have place := (step.meet m o ins ⟨_,_,slot⟩).2.2.1
        obtain ⟨_,_,rfl⟩ := read.heap hl
        simp [Exec.In,Exec.fp,ev,Ev.fp,place,Warp.env_meet] at hx
      | _ => simp [Exec.In,Exec.fp,Ev.fp,ev] at hx
  exact ⟨(classify hi hm hx).data,(classify hi hm hx).no_write⟩

end Lachesis.FA4Clc.Proof.Input
