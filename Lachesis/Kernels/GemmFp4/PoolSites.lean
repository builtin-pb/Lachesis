import Kernels.GemmFp4.NoBar

/-! # Warp zero manages a single pair of blocks -/
namespace Lachesis.GemmFp4
open Front Static Warp Stall
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {p : Spot} {i : Nat}

theorem steps_iff {p : Spot} (line : p.pc ∈ tensorLines) : Made t win p ↔ kind t = 0 ∧ (p = ⟨0,0,0,0,643⟩ ∨ p = farewell t 872 ∨ p = farewell t 881) := by
  constructor
  · intro made
    simp only [tensorLines,List.mem_cons,List.not_mem_nil,or_false] at line
    rcases line with e | e | e <;> locate made e with h
    exacts [⟨h.2,.inl h.1⟩,⟨h.2,.inr (.inl h.1)⟩,⟨h.2,.inr (.inr h.1)⟩]
  · rintro ⟨zero,rfl | rfl | rfl⟩
    · exact (made_iff (by decide)).mpr (.inl ⟨rfl,by simp [Role.inHead,role,zero]⟩)
    all_goals exact (made_iff (by simp only [farewell]; decide)).mpr (.inr (.inr ⟨rfl,by simp [Role.inTail,role,zero,farewell]⟩))

theorem first_lane (zero : kind t = 0) (lane : t.2.val % 32 = 0) : t.2.val = 0 := by
  unfold kind at zero; split_ifs at zero <;> omega

abbrev grantAt : Spot := ⟨0,0,0,0,643⟩

theorem Contract.even (h : Contract ℓ text.program) (t : Thread ℓ) :
    evenCta ℓ.clusters t.1 = 2 * pair t := by
  rw [evenCta,h.cta_eq,h.rank_eq,Nat.mod_eq_of_lt (rank_lt t),Nat.sub_self,Nat.add_zero]

theorem Contract.pool (h : Contract ℓ text.program) (t : Thread ℓ) :
    ((ℓ.prog text.program).env t).alloc = some (.alloc (2 * pair t) 2) := by
  rw [pool_eq rfl,h.even]

theorem Contract.side (h : Contract ℓ text.program) (t : Thread ℓ) :
    ((ℓ.prog text.program).env t).side = rank t := by
  have pa : ((ℓ.prog text.program).env t).pair = some (pairOf ℓ.clusters t.1) := ite_eq_left (e := none) grouped
  simp only [Env.side,pa,Option.isSome_some,ite_true,h.rank_window,Option.getD_some,Nat.mod_eq_of_lt (rank_lt t)]

theorem Contract.leads (h : Contract ℓ text.program) (t : Thread ℓ) (zero : kind t = 0) :
    ((ℓ.prog text.program).env t).leads = decide (t.2.val = 0) := by
  change (ℓ.env text.program t.1.val t.2.val).leads = _
  have low : t.2.val < 32 := by unfold kind at zero; split_ifs at zero <;> omega
  have mask : (ℓ.env text.program t.1.val t.2.val).lanes = full := by
    rw [KLaunch.env_lanes,Nat.div_eq_of_lt low,h.threads]
    rfl
  rw [Env.leads,mask,Env.lane]
  have high : t.2.val % 32 = t.2.val := Nat.mod_eq_of_lt low
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  change some (0 : Fin 32) = some ⟨t.2.val % 32,Nat.mod_lt _ (by decide)⟩ ↔ _
  rw [Option.some.injEq,Fin.ext_iff]
  simpa only [high,Fin.val_zero] using (eq_comm (a := 0) (b := t.2.val))

theorem leader (h : Contract ℓ text.program) (t : Thread ℓ) (i : Nat) (lt : i < 2) :
    ∃ s : Thread ℓ, pair s = pair t ∧ rank s = i ∧ s.2.val = 0 ∧ kind s = 0 := by
  have size := h.ctas
  have low := h.pair_lt t
  refine ⟨(⟨2*pair t + i,by omega⟩,⟨0,by rw [h.threads]; decide⟩),?_,?_,rfl,by simp [kind]⟩
  · change (2*pair t + i)/2 = pair t
    omega
  change (2*pair t + i)%2 = i
  omega

theorem at_tensor (zero : kind t = 0) (site : p = grantAt ∨ p = farewell t 872 ∨ p = farewell t 881) :
    ∃ i : Nat, ∃ c : Slot, (tape t (wins ℓ t))[i]? = some c ∧ c.op.isSome ∧ c.spot = p := by
  have line : p.pc ∈ tensorLines := by rcases site with rfl|rfl|rfl <;> simp [tensorLines,farewell]
  obtain ⟨c,mem,op,eq⟩ := (steps_iff (win := wins ℓ t) line).mpr ⟨zero,site⟩
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨i,c,hit,op,eq⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.at_tensor
