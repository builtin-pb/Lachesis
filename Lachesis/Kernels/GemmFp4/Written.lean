import Kernels.GemmFp4.Away

/-! # Writes to the first 104 bytes of the shared array -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u o : Nat} {p : Spot}
  {f : Ref} {inst : Instr Nat} {c : Slot}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

def Ref.writes (l : Loc) (r : StepOut Loc) : Ref → Prop
  | .own k j => ∃ b : Access Loc Empty .thread, (r.own[k]?).bind (·[j]?) = some (.acc b) ∧ b.op.writes ∧ l ∈ b.fp
  | .unit k j => ∃ b, (r.unit[k]?).bind (·[j]?) = some b ∧ b.op.writes ∧ l ∈ b.fp

theorem Ref.writes.touch {l : Loc} (hit : f.writes l r) : Touch r l true := by
  cases f with
  | own =>
    obtain ⟨b,step,wr,mem⟩ := hit
    exact wr ▸ Touch.own step mem
  | unit =>
    obtain ⟨b,step,wr,mem⟩ := hit
    obtain ⟨ls,outer,inner⟩ := Option.bind_eq_some_iff.mp step
    exact .inr ⟨_,List.mem_of_getElem? outer,_,List.mem_of_getElem? inner,mem,wr⟩

theorem Gives.payer (h : Contract ℓ text.program) (g : Gives t p inst) (run : Took Eₜ s inst r z)
    (lo : o < 104) (hit : f.writes (octet u o) r) :
    ∃ (w : Word) (n : Nat) (x : Seat), w.Real ℓ ∧ x ∈ due w ∧ Pays ℓ w n x t p f := by
  cases g with
  | arrive real due names pay told =>
    obtain ⟨_,rfl⟩ := arrival_record (h.mbar names real.off.1 real.off.2) told.2 run
    cases f with
    | own k j =>
      obtain ⟨b,at_,_⟩ := hit
      rcases k with _|k <;> rcases j with _|j <;> simp at at_
      exact ⟨_,_,_,real,due,pay⟩
    | unit => simp [Ref.writes] at hit
  | commit all =>
    obtain ⟨w,n,x,real,_,_,rfl,_⟩ := all 0 (by decide)
    obtain ⟨_,_,rfl⟩ := h.commit_record real.off.1 real.off.2 run
    cases f with
    | own k j =>
      obtain ⟨b,at_,_⟩ := hit
      rcases k with _|k <;> rcases j with _|_|j <;> simp at at_
    | unit k j =>
      obtain ⟨b,at_,_⟩ := hit
      rcases k with _|_|k <;> rcases j with _|j <;> simp at at_
      all_goals
        first | (obtain ⟨w,n,x,re,d,_,_,p,_⟩ := all 0 (by decide); exact ⟨_,_,_,re,d,p⟩)
              | (obtain ⟨w,n,x,re,d,_,_,p,_⟩ := all 1 (by decide); exact ⟨_,_,_,re,d,p⟩)
  | load hi big pay brings into placed box =>
    rename_i i _ dst total _ _ _ _
    obtain ⟨ls,ld,lf,_,_,rfl,_,away,_⟩ := h.box_record hi into placed box run
    have far : octet u o ∉ ld ++ lf := by
      intro mem
      obtain ⟨k,_,eq⟩ := (away _).mp mem
      have := (Loc.byte.inj eq).2.2
      omega
    simp only [List.mem_append,not_or] at far
    cases f with
    | own k j =>
      obtain ⟨b,at_,_⟩ := hit
      rcases k with _|k <;> rcases j with _|j <;> simp at at_
    | unit k j =>
      obtain ⟨b,at_,wr,mem⟩ := hit
      cases e : lf.isEmpty <;> rcases k with _|k <;> rcases j with _|_|_|_|j <;> simp [e] at at_
      all_goals subst b; simp only [Op.writes,Bool.false_eq_true,far.1,far.2] at wr mem
      all_goals
        have d := (brings_due (z := pair t) (g := i) (rank_lt t) brings).1
        exact ⟨.full (pair t) i,_,_,⟨big,hi⟩,d,pay⟩

theorem initial_write (h : Contract ℓ text.program) (made : Made t (wins ℓ t) p)
    (run : Took Eₜ s (callAt t p (data s)) r z) (writes : mute (callAt t p (data s)) = false)
    (lo : o < 104) (hit : f.writes (octet u o) r) (line : p.pc ∉ payLines) :
    ∃ i n, (p.pc,i,n) ∈ seeds0 ++ seeds5 ∧ p = heading p.pc ∧ f = .own 0 0 ∧
      u = t.1.val ∧ i ≤ o ∧ o < i+8 ∧ ∃ b, r.own[0]? = some [.acc ⟨bytes t.1 i 8,.fresh b⟩] := by
  have other := leaves (t := t) (x := data s) line
  have al : callAt t p (data s) = .alloc (.imm (place (rank t) hand)) (.imm 512) → p.pc = 643 := by
    unfold callAt
    by_lines first | exact fun _ => by assumption | exact nofun
  generalize callAt t p (data s) = i at run other writes al
  cases other with
  | idle quiet =>
    have := (Bool.and_eq_true_iff.mp quiet).1
    simp [writes] at this
  | wait => cases writes
  | keep hi hj four =>
    have tid := t.2.isLt; have := h.threads
    rename_i i j xs x
    have small : j ^^^ (t.2.val / 2 % 4) < 4 := Nat.xor_lt_two_pow (n := 2) hj (Nat.mod_lt _ (by decide))
    obtain ⟨a,ha,b,hb,loc⟩ := hit.touch.store run rfl
    rw [List.length_map,four] at ha
    rw [Nat.add_assoc,place_add,h.located .own (by unfold stagedAt; omega) (Nat.mod_one _) (Nat.mod_one _)] at loc
    have := (Loc.byte.inj (Option.some.inj loc)).2.2
    unfold stagedAt at this
    omega
  | alloc =>
    obtain ⟨zero,_⟩ := (steps_iff (by rw [al rfl]; decide)).mp made
    cases f with
    | own =>
      obtain ⟨_,ev,_,mem⟩ := hit
      exact (away_take h zero lo run ev mem).elim
    | unit =>
      have unit := (take_record h zero run).1
      simp [Ref.writes,unit] at hit
  | init seed =>
    obtain ⟨_,_,rfl⟩ := h.seeds_record seed run
    cases f with
    | own k j =>
      obtain ⟨b,ev,_,mem⟩ := hit
      rcases k with _|k <;> rcases j with _|j <;> simp at ev
      subst b
      obtain ⟨home,lo,hi⟩ := octet_mem.mp mem
      exact ⟨_,_,seed,((seed_made seed).mp made).1,rfl,home,lo,hi,_,rfl⟩
    | unit => simp [Ref.writes] at hit

end Lachesis.GemmFp4
