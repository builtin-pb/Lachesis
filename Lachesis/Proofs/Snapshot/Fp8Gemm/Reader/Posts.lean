import Proofs.Snapshot.Fp8Gemm.Reader.Roster
import Proofs.Snapshot.Fp8Gemm.Scheduler.Request
import Proofs.Snapshot.Fp8Gemm.Traffic.Rings

/-!
# From an arbitrary observed write to its lane and ordinal

This uses the response intervals only on the workers, whose visits
are nonuniform. On the scheduler it uses the list of changing records,
since predication and branches change the position of the response.
-/
namespace Lachesis.Gemm.Job
open Front Project Flow Scheduler Reader Reader.Journal Traffic

variable {ℓ : KLaunch} {a b c u i k j home : Nat} {rs : List (StepOut Loc)}
  {t : Fin ℓ.nthreads} {x : Trace (ℓ.env program u t) rs} {w : Journal}
  {out : StepOut Loc}
  (h : Host ℓ program a b c)
local notation "L" => t.val%32
local notation "Z" => job (ℓ.clusters.rank u) (t.val/32)

include h in
theorem outside {m : Nat} (issued : x.Says k (arrive (localAt 320 m) 0))
    (hr : rs[k]? = some out) (hit : Touch out (octet home j) true) (mem : schedulerByte j) :
    False := by
  obtain ⟨v,rfl⟩ := issued.arrive hr
    (h.barrier (off := Scheduler.word 320 m) layout (.there 0 (by decide))
      (by unfold Scheduler.word slot; omega) (by unfold Scheduler.word; omega))
    (by decide) (by decide)
  cases hit with
  | unit hu => contradiction
  | own stage ev loc =>
    cases List.mem_singleton.mp stage
    cases List.mem_singleton.mp ev
    obtain ⟨_,left,right⟩ := Traffic.within loc
    unfold Scheduler.word slot at left right
    unfold schedulerByte at mem
    omega

def Posting (q : Job) (l i : Nat) (w : Journal) (k : Nat) : Prop :=
  q ≠ idle ∧ ∃ m ≤ w.last, k = w.ack m ∨
    (q = .schedule ∧ ((l < 4 ∧ k = Scheduler.pos i l m+21) ∨
      (l = 0 ∧ k = Scheduler.pos i l m+26)))

theorem post_site {pc l : Nat} (d : Client) (lo : (work d).beginAt ≤ pc)
    (hi : pc ≤ (work d).finish)
    (site : Traffic.credit pc ∨ (pc = 747 ∧ l < 4) ∨ pc = 752) :
    pc = (Reader.sites d).probe + 22 := by
  simp [Traffic.credit] at site
  cases d <;> simp [beginAt,finish,Reader.sites] at lo hi ⊢ <;> omega

include h in
theorem Roster.posts (s : Roster (u := u) (t := t) x i w)
    (hr : rs[k]? = some out) (hit : Touch out (octet home j) true) (mem : schedulerByte j)
    (source : Writer ℓ u t home j (x.st k).pc out) :
    (∃ off, 208 ≤ off ∧ off < 240 ∧ off%8 = 0 ∧ (x.st k).pc = startPC off) ∨
    Posting Z L i w k := by
  rcases source.ring mem with init | site
  · exact .inl init
  right
  have bound : 372 < (x.st k).pc ∧ (x.st k).pc < 1853 := by
    simp [Traffic.credit] at site
    omega
  obtain ⟨_,choice⟩ := s.chose
  obtain ⟨lo,first,last⟩ := choice.range bound.1 bound.2 hr hit.not_empty
  have hk := (List.getElem?_eq_some_iff.mp hr).choose
  cases eq : Z with
  | idle => rw [eq] at first; exact (bound.2.not_ge first).elim
  | schedule =>
    obtain ⟨sch,defw⟩ := s.scheduler eq
    obtain ⟨m,hm,atM⟩ := sch.changes lo hr hit
    refine ⟨by decide,m,hm,?_⟩
    rcases atM with rfl | ⟨arm,rfl⟩ | ⟨lead,rfl⟩ | same
    · exact (outside h (sch.sends hm).done hr hit mem).elim
    · exact .inr ⟨rfl,.inl ⟨armed arm,rfl⟩⟩
    · exact .inr ⟨rfl,.inr ⟨leads lead,rfl⟩⟩
    left
    conv => rhs; rw [defw,controller_ack]
    exact same
  | work d =>
    rw [eq] at first last
    have exactPC := post_site d first last site
    obtain ⟨head,whereAt,session,defw⟩ := s.work d eq (lo.trans hk.le)
    obtain ⟨m,hm,pos⟩ := session.covers hk.le (by omega) (by omega)
    refine ⟨by simp,m,hm,.inl ?_⟩
    conv => rhs; rw [defw]
    change k = whereAt m+5+13+4
    omega

end Lachesis.Gemm.Job
