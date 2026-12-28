import Kernels.FA4SplitContext.W15ElectionSync
import Kernels.FA4SplitContext.W15ElectionTable

/-! # Every shuffle, ballot and election increments the warp's ordinal -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m i j v x d k y : Nat} {o : Offer}
  {s z : State} {r : Record} {op : Instr Reg}
  {src arg cut : Src Reg} {mode : ShflMode}

theorem given (P : Journey H t m i o j s) (h : known (Check.need s.pc) src) :
    ∃ v, s.val (S.prog.env t) src = some v := by
  cases src with
  | reg d => exact (P.rtc.defined P.ht).1 d (List.contains_iff_mem.mp h)
  | imm d => exact ⟨d,rfl⟩
  | _ => contradiction

def gather (s : State) (x d : Nat) (at_ : Nat × Bool) (a : Told) :=
  (a.ins ⟨at_.1 % 32,Nat.mod_lt _ (by decide)⟩).map fun w =>
    (s.set x w.arg).set d (if at_.2 then 1 else 0)

theorem shuffle (x d : Nat) (mode : ShflMode) (h : s.val (S.prog.env t) src = some v)
    (b : s.val (S.prog.env t) arg = some k) (q : s.val (S.prog.env t) cut = some y) :
    Acting t s (.shfl mode x d src arg cut (.imm full)) (v % 2^32)
      (gather s x d (shflSrc mode (S.prog.env t).lane k y)) := by
  intro a b'
  change ((s.val (S.prog.env t) src).bind fun _ => _) = _
  simp only [h,Option.bind_some,b,q,Option.bind_eq_bind]
  rfl

theorem ballot (x : Nat) (h : s.val (S.prog.env t) src = some v) :
    Acting t s (.vote .ballot x src false (.imm full))
      (if ((v != 0) != false) then 1 else 0)
      (fun a => some (s.set x (voteOf .ballot a.ins))) := by
  intro a b
  change ((s.val (S.prog.env t) src).bind fun _ => _) = _
  rw [h]
  rfl

theorem elected (H : History c S p f a) (ht : t.1.val=1) (x d : Nat) :
    Acting t s (.elect x d (.imm full)) 0
      (fun _ =>
        let w := Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)
        some ((s.set x w).set d (if w = (S.prog.env t).lane then 1 else 0))) := by
  intro a b
  change (((S.prog.env t).elected full).bind fun _ => _) = _
  rw [Tile.chosen H ht]
  rfl

theorem acting (P : Journey H t m i o j s) {g op}
    (h : issuing s.pc (g,op)) :
    g = none ∧ op.mask = some (.imm full) ∧ ∃ v after, Acting t s op v after := by
  unfold issuing at h
  split at h
  · rename_i mode x d a b cut m line
    cases line
    simp only [Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨⟨⟨rfl,ha⟩,hb⟩,hc⟩ := h
    obtain ⟨_,a'⟩ := given P ha
    obtain ⟨_,b'⟩ := given P hb
    obtain ⟨_,c'⟩ := given P hc
    exact ⟨rfl,rfl,_,_,shuffle x d mode a' b' c'⟩
  · rename_i x a m line
    cases line
    obtain ⟨eq,h⟩ := Bool.and_eq_true_iff.mp h
    cases Nat.beq_eq.mp eq
    obtain ⟨_,a'⟩ := given P h
    exact ⟨rfl,rfl,_,_,ballot x a'⟩
  · rename_i x d m line
    cases line
    cases Nat.beq_eq.mp h
    exact ⟨rfl,rfl,_,_,elected H P.ht x d⟩
  contradiction

theorem tick (P : Journey H t m i o j s)
    (ok : (!(Tile.lineAt s.pc).2.mask.isSome || issuing s.pc (Tile.lineAt s.pc)))
    (step : Next (S.prog.env t) s r z) :
    z.meets = s.meets + if (Tile.lineAt s.pc).2.mask.isSome then 1 else 0 := by
  cases eq : (Tile.lineAt s.pc).2.mask.isSome
  · have absent : ¬∃ l o ins, Warp.MeetR r l o ins := by
      rintro ⟨_,_,_,h⟩
      exact Bool.noConfusion (eq.symm.trans (met H P.ht step h).1)
    rw [(Warp.next_meets step).1,if_neg absent]
    rfl
  have ok' := (Bool.or_eq_true_iff.mp ok).resolve_left (by simp [eq])
  obtain ⟨_,code,_⟩ := Tile.decoded_step H P.ht step
  cases h : Tile.lineAt s.pc with
  | mk g op =>
    rw [h] at ok' code
    obtain ⟨rfl,mask,_,_,act⟩ := acting P ok'
    obtain ⟨_,_,hc,facts⟩ := Warp.stepFacts
      (Combine.Control.real step ((act.can mask).valid code rfl))
    cases Option.some.inj (hc.symm.trans code)
    rw [facts.meets,if_pos ⟨rfl,by rw [mask]; rfl⟩]
    rfl

end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.tick
