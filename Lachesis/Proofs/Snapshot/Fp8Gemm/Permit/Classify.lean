import Proofs.Snapshot.Fp8Gemm.Permit.Reuse
import Proofs.Snapshot.Fp8Gemm.Traffic.Control
import Proofs.Snapshot.Fp8Gemm.CLC.Physical

/-! # Only the manager's first arrival can return a loader credit -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {r : Fin 4} {l : Fin 32}
  {x : Actor} {n i j k : Nat}
open CLC (turn cell slot_turn turn_index turn_inj advance)
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e : E} {s : Fin 2} {d : Side} {w : Key}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

open Traffic

theorem region {home : Nat} (whereAt : CLC.classified v u e)
    (hit : G.In e (octet home j)) : schedulerByte j := by
  rcases whereAt with ⟨w',edit⟩ | ⟨r,i,paid⟩
  · rw [Exec.In,CLC.edited v u edit] at hit
    obtain ⟨k,eq,lo,hi,_⟩ := CLC.location_byte u hit
    have := (Loc.byte.inj eq).2.2
    exact .inl (by omega)
  obtain ⟨_,_,_,_,ev⟩ := CLC.data_event v u paid
  rw [Exec.In,Exec.fp,ev] at hit
  obtain ⟨_,lo,hi⟩ := Traffic.within hit
  unfold Scheduler.payload slot at lo hi
  exact .inr (by omega)

theorem manager_post {out : StepOut Loc} {home : Nat}
    (wr : G.Writes e) (point : G.In e (octet home j)) (sep : ¬schedulerByte j)
    (pos : (v.name e).record = some (S l,k)) (hr : (runs (S l))[k]? = some out)
    (hit : Touch out (octet home j) true) (lo : v.entry (S l) ≤ k) :
    ∃ i ≤ (B (manager l)).last, k = post v u .refund l i := by
  obtain ⟨sch,eq⟩ := v.schedule u l
  obtain ⟨i,hi,actual⟩ := sch.changes lo hr hit
  rcases actual with paid | later
  · exact ⟨i,hi,paid⟩
  exfalso
  apply sep
  refine region v u (CLC.location_write v u (x := manager l) wr pos ⟨by change Job.schedule ≠ .idle; decide,i,hi,?_⟩) point
  rcases later with ⟨small,whereAt⟩ | ⟨lead,whereAt⟩ | atAck
  · exact .inr ⟨rfl,.inl ⟨armed small,whereAt⟩⟩
  · exact .inr ⟨rfl,.inr ⟨leads lead,whereAt⟩⟩
  left
  change k = (v.book (T (manager l))).ack i
  conv => rhs; rw [eq,Journal.controller_ack]
  exact atAck

theorem as_edit (hi : i ≤ (B (writer d l)).last)
    (pos : (v.name e).record = some (T (writer d l),post v u d l i)) :
    (ledger v u).Edit (d,cell i) e := by
  refine ⟨i/2,l,posted v u ?_⟩
  have hr := List.getElem?_eq_getElem (v.index.record pos)
  have tr := posted_row v u (out := (runs (T (writer d l)))[post v u d l i]'(v.index.record pos)) (s := cell i) (n := i/2) (d := d) (l := l)
  rw [turn_index] at tr ⊢
  obtain ⟨b,row⟩ := tr hi hr
  rw [row] at hr
  exact ⟨hi,v.index.singleton pos hr⟩

theorem actor {out : StepOut Loc} {home : Nat}
    (wr : G.Writes e) (point : G.In e (octet home j)) (sep : ¬schedulerByte j)
    (pos : (v.name e).record = some (T x,k)) (hr : (runs (T x))[k]? = some out)
    (hit : Touch out (octet home j) true)
    (site : ((v.run (T x)).st k).pc = 419 ∨ ((v.run (T x)).st k).pc = 736) :
    ∃ w, (ledger v u).Edit w e := by
  obtain ⟨lo,which⟩ := identify v (site.imp_right Or.inl) hr hit
  rcases which with ⟨task,zero,pc⟩ | mgr
  · obtain ⟨i,hi,rfl⟩ := at_offer v zero task lo pc hr hit
    change job _ _ = _ at task
    rw [place_job] at task
    rw [place_rank] at zero
    obtain ⟨⟨r,w⟩,l⟩ := x
    have warp : w.val = 2 := by
      change job r w = .work .loader at task
      unfold job at task
      split_ifs at task <;> first | assumption | contradiction
    obtain rfl : r = 0 := Fin.ext zero
    obtain rfl : w = 2 := Fin.ext warp
    exact ⟨_,as_edit v u (d := .offer) (l := l) hi pos⟩
  rw [place_job] at mgr
  obtain ⟨_,l⟩ := x
  have same := (scheduler_iff _).mp mgr
  rw [same] at pos hr lo
  obtain ⟨i,hi,rfl⟩ := manager_post v u (l := l) wr point sep pos hr hit lo
  exact ⟨_,as_edit v u (d := .refund) (l := l) hi pos⟩

end Lachesis.Gemm.Permit
