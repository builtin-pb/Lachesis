import Proofs.Snapshot.Fp8Gemm.Traffic.Rings
import Proofs.Snapshot.Fp8Gemm.Prologue.Layout

/-! # Physical partition outside the CLC ring -/
namespace Lachesis.Gemm.Traffic
open Front Project

variable {ℓ : KLaunch} {u t home j pc k : Nat} {out : StepOut Loc}

theorem reply_region {raw : Nat} {w x y z : Val} (hk : k < 2)
    (hit : Touch (sent ℓ u (352+16*k) (208+8*k) raw w x y z) (octet home j) true) :
    schedulerByte j := by
  unfold schedulerByte
  cases hit with
  | own hs he =>
    cases List.mem_singleton.mp hs
    simp at he
  | unit hu ha hb =>
    simp only [sent,List.mem_cons,List.not_mem_nil,or_false] at hu
    have one {v a : Nat} {z : Val} {b : Access Loc Nat .unit}
        (member : b ∈ copy v (352+16*k) (208+8*k) a z) (mem : octet home j ∈ b.fp) :
        schedulerByte j := by
      simp only [copy,List.mem_cons,List.not_mem_nil,or_false] at member
      unfold schedulerByte
      rcases member with rfl|rfl <;> have := within mem <;> omega
    rcases hu with rfl|rfl|rfl|rfl <;> exact one ha hb

set_option maxHeartbeats 600000 in
/-- Select only the sites still capable of writing the indicated
word. The bounds on the left of each disjunct are byte bounds. -/
theorem Writer.control (w : Writer ℓ u t home j pc out)
    (hit : Touch out (octet home j) true) (low : j < 344) (sep : ¬schedulerByte j) :
    pc < 372 ∨
    (j < 64 ∧ (pc = 447 ∨ pc = 503 ∨ inboundPC pc)) ∨
    (64 ≤ j ∧ j < 128 ∧ pc = 997) ∨
    (240 ≤ j ∧ j < 272 ∧ pc = 1013) ∨
    (272 ≤ j ∧ j < 304 ∧ pc = 1740) ∨
    (304 ≤ j ∧ j < 320 ∧ pc = 419) ∨
    (320 ≤ j ∧ j < 336 ∧ pc = 736) ∨
    (336 ≤ j ∧ (pc = 1065 ∨ pc = 1078)) := by
  cases w with
  | store hs => have := hs.bounds; omega
  | alloc => omega
  | tile _ _ _ _ _ from_ => have := (Input.low _ _).trans from_; omega
  | signal hp => exact .inr (.inl ⟨by omega,.inr (.inr hp)⟩)
  | commit kind _ _ span =>
    have := within span
    rcases kind with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inr (.inr (.inl ⟨by omega,by omega,rfl⟩))
    exact .inr (.inr (.inr (.inl ⟨by omega,by omega,rfl⟩)))
  | arrive kind _ span =>
    have := within span
    right
    rcases kind with ⟨rfl,_⟩|⟨pc,_⟩|⟨rfl,_⟩|⟨pc,_⟩|⟨rfl,_⟩
    · exact .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,rfl⟩))))
    · exact .inl ⟨by omega,pc.imp_right Or.inl⟩
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,pc⟩)))))
    exact .inr (.inr (.inr (.inl ⟨by omega,by omega,rfl⟩)))
  | init bound al pos =>
    have := (Prologue.Aligned.checked ⟨bound,al⟩).1
    unfold Prologue.region at this
    exact .inl (by omega)
  | ack _ _ span | arm _ _ _ span =>
    have := within span
    unfold schedulerByte at sep
    omega
  | reply p hk eq => subst out; exact (sep (reply_region hk hit)).elim

/-- Past the barriers' words a write is a reply's, the address's, a strip's or a tile's. -/
theorem Writer.data (w : Writer ℓ u t home j pc out) (hit : Touch out (octet home j) true) (hi : 344 ≤ j) :
    (352 ≤ j ∧ j < 384) ∨ (384 ≤ j ∧ j < 388 ∧ pc = 813 ∧ home = u) ∨
      (home = u ∧ ∃ off n, StoreAt t pc off n ∧ off ≤ j ∧ j < off + n*4 ∧ 512 ≤ j ∧ j < 33792) ∨ (33792 ≤ j ∧ inboundPC pc) := by
  cases w with
  | store hs eq lo up => have := hs.bounds; exact .inr (.inr (.inl ⟨eq,_,_,hs,lo,up,by omega,by omega⟩))
  | alloc pc eq lo up => exact .inr (.inl ⟨lo,up,pc,eq⟩)
  | tile pc _ _ _ _ from_ => exact .inr (.inr (.inr ⟨(Input.low _ _).trans from_,pc⟩))
  | signal => omega
  | init _ _ _ _ span | ack _ _ span | arm _ _ _ span => have := within span; omega
  | commit _ _ _ span | arrive _ _ span => have := within span; omega
  | reply _ hk eq => subst eq; have := reply_region hk hit; unfold schedulerByte at this; omega

theorem Writer.inbound (w : Writer ℓ u t home j pc out) (hit : Touch out (octet home j) true) (hi : 33792 ≤ j) : inboundPC pc := by
  rcases w.data hit (by omega) with _|_|⟨_,_,_,_,_⟩|⟨_,pc⟩ <;> first | exact pc | omega

end Lachesis.Gemm.Traffic
