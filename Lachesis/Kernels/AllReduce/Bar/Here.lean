import Kernels.AllReduce.CountOfPlans
import Kernels.AllReduce.Norm.Barrier
import Proofs.Kit.Round

/-! # The two CTA stages of a barrier record

The first two stages belong to the warp meeting. Every lane then makes an arrival. At barrier one only the first warp waits. At barrier zero every lane waits. Each word is used in just one phase. -/

namespace Lachesis.AllReduce
open Front

inductive CtaBar where
  | count
  | sums

namespace CtaBar

variable {S : Launches} {C : Calls} {H : History S C} {P : ∀ t, H.Prefix t}
    {t : S.Thread} {i k c : Nat} {o : Option Nat} {n : Fin 16}
    {x : Ev Location} {v : Told}

def meeting : CtaBar → Nat
  | count => 0
  | sums => 6

def form (b : CtaBar) := if b.meeting = 0 then 896 else 0

def waits (b : CtaBar) (tid : Nat) : Bool := b.meeting != 0 || tid < 32

def pos (b : CtaBar) (N : History.NormPlans P) (t : S.Thread) (ht : 8 ≤ t.1.val%16) : Nat :=
  match b with
  | count => entry t.1.val+48
  | sums => Norm.atSync t.2.2.val ((N t ht).saveAt+61+15)

def told (b : CtaBar) (N : History.NormPlans P) (t : S.Thread) (ht : 8 ≤ t.1.val%16) : Told :=
  match b with
  | count => (N t ht).count
  | sums => (N t ht).sync

theorem injective {b b' : CtaBar} (h : Norm.part b.meeting = Norm.part b'.meeting) :
    b = b' := by
  cases b <;> cases b' <;> first | rfl | contradiction

def arrive (b : CtaBar) (t : S.Thread) (v : Told) : Ev Location :=
  .acc ⟨[(S.prog.env t).bar (Norm.part b.meeting)],
    .rmw (.strong (.relaxed,.release) .cta) (.bar (b.form,none) 0 896 1) none (v.own 2)⟩

def wait (b : CtaBar) (t : S.Thread) (v : Told) : Ev Location :=
  .acc ⟨[(S.prog.env t).bar (Norm.part b.meeting)],
    .read (.strong .acquire .cta) (.wait (.past (v.own 2).phase)) (v.own 3)⟩

variable (b : CtaBar)

theorem stages : Norm.barrier (S:=S) t b.meeting v =
    ⟨(Norm.rendezvous (S:=S) t b.meeting (Norm.part b.meeting).val v ++ [[b.arrive (S:=S) t v]]) ++
      if b.waits t.2.2.val then [[b.wait (S:=S) t v]] else [],[]⟩ := by
  rw [List.append_assoc]
  rfl

theorem arrival :
    Record.Has (Norm.barrier (S:=S) t b.meeting v) 2 (b.arrive (S:=S) t v) := by
  rw [b.stages]
  exact ⟨0,rfl⟩

theorem awaited (hw : b.waits t.2.2.val) :
    Record.Has (Norm.barrier (S:=S) t b.meeting v) 3 (b.wait (S:=S) t v) := by
  rw [b.stages,ite_eq_left hw]
  exact ⟨0,rfl⟩

theorem single {j} (h : ((Norm.barrier (S:=S) t b.meeting v).own[2]?).bind (·[j]?) = some x) :
    j = 0 := by
  rw [b.stages] at h
  cases j with
  | zero => rfl
  | succ => contradiction

theorem later (hit : Record.Has (Norm.barrier (S:=S) t b.meeting v) k x) (hk : 2 ≤ k) :
    (k = 2 ∧ x = b.arrive (S:=S) t v) ∨
      (k = 3 ∧ b.waits t.2.2.val ∧ x = b.wait (S:=S) t v) := by
  rw [b.stages] at hit
  rcases k with _|_|_|_|k
  · omega
  · omega
  · left
    obtain ⟨j,h⟩ := hit
    cases j with
    | zero => exact ⟨rfl,(Option.some.inj h).symm⟩
    | succ => contradiction
  · right
    obtain ⟨j,h⟩ := hit
    split at h
    next hw =>
      cases j with
      | zero => exact ⟨rfl,hw,(Option.some.inj h).symm⟩
      | succ => contradiction
    contradiction
  · obtain ⟨j,h⟩ := hit
    split at h <;> contradiction

theorem named (hit : Record.Has (Norm.barrier (S:=S) t b.meeting v) k x)
    (hl : (o,Loc.bar c n) ∈ x.fp) :
    o = some t.1.val ∧ c = t.2.1.val ∧ n = Norm.part b.meeting ∧ 2 ≤ k := by
  have hk : 2 ≤ k := by
    obtain ⟨j,h⟩ := hit
    rw [b.stages] at h
    rcases k with _|_|k
    · rcases j with _|_|j
      · have eq : x = .meet _ _ _ := (Option.some.inj h).symm
        simp [eq,Ev.fp,History.meet] at hl
      · have eq : x = .acc _ := (Option.some.inj h).symm
        simp [eq,Ev.fp,History.meet] at hl
      · contradiction
    · cases j with
      | zero =>
        have eq : x = .acc _ := (Option.some.inj h).symm
        simp [eq,Ev.fp,History.meet] at hl
      | succ => contradiction
    · omega
  rcases b.later hit hk with ⟨_,rfl⟩|⟨_,_,rfl⟩
  · simpa [arrive,Ev.fp,History.bar,hk] using hl
  · simpa [wait,Ev.fp,History.bar,hk] using hl

end CtaBar
end Lachesis.AllReduce
