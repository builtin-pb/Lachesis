import Kernels.GemmFp4.PoolSites
import Kernels.GemmFp4.Permit

/-! # Returning the permit and freeing the columns

Only lane zero updates the pool. Every lane can wait for its peer
after that stage, including those that skip the update. -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {pc : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

def leaveOp (pc i : Nat) : Upd := if pc = 875 then .relinquish i else .dealloc i 0 16
def leaveTest (pc i : Nat) : Cond := if pc = 875 then .relinquished i else .freed i 0 16

theorem leave_record (h : Contract ℓ text.program) (zero : kind t = 0) (line : pc = 875 ∨ pc = 888)
    (v : Took Eₜ s (callAt t (farewell t pc) (data s)) r z) :
    r.unit = [] ∧ ((r.fails = false ∨ ∃ k j : Nat, ∃ b : Access Loc Empty .thread,
      (r.own[k]?).bind (·[j]?) = some (.acc b)) →
    ∃ (told : Told) (key : Nat) (x y : Val) (blk : Bool) (rest : List (Ev Loc)),
      (rest = [] ∨ pc = 888 ∧ ∃ w, rest = [.acc ⟨rectangle t.1 0 128 512,.rmw .weak (.dealloc (rank t) 0 16) none w⟩]) ∧
      (∀ b : Access Loc Empty .thread, .acc b ∈ rest → b.op.blocks = false ∧ b.op.writes ∧ ∀ u, Loc.alloc u 2 ∉ b.fp) ∧
      r.own = syncEvs Eₜ s full key false told ++
        ((if t.2.val = 0 then [.acc ⟨[.alloc (2 * pair t) 2],.rmw .weak (leaveOp pc (rank t)) none x⟩ :: rest] else []) ++
        if blk then [[.acc ⟨[.alloc (2 * pair t) 2],.read .weak (.wait (leaveTest pc (1 - rank t))) y⟩]] else [])) := by
  obtain ⟨told,pick,step⟩ := v
  have pa : (Eₜ).pair = some (pairOf ℓ.clusters t.1) := ite_eq_left (e := none) grouped
  have span : (Eₜ).span 0 tmemLanes (unitCols * 16) = some (rectangle t.1 0 128 512) :=
    locate_span ℓ text.program t.1 t.2 le_rfl (by decide)
  rcases line with rfl|rfl
  · change Instr.step _ _ _ _ .relinquish = _ at step
    simp only [Instr.step,h.pool,Option.bind_eq_bind,Option.bind_some] at step
    obtain ⟨ls,eq,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases step
    swap
    · refine ⟨rfl,?_⟩
      rintro (bad | ⟨(_|_|k),(_|_|j),b,hit⟩) <;> first | cases bad | simp [meetEv] at hit
    refine ⟨rfl,fun _ => ⟨told,0,told.own 2,told.own 3,pick.num 0 != 0,[],.inl rfl,by simp,?_⟩⟩
    simp only [Env.peerWait,pa,Option.isSome_some,Bool.and_true,h.side,h.leads t zero,decide_eq_true_eq] at eq ⊢
    split at eq <;> cases eq <;> simp only [*,↓reduceIte] <;> rfl
  change Instr.step _ _ _ _ (.dealloc (.imm 0) (.imm 512)) = _ at step
  simp only [Instr.step,h.pool,TState.val,show nUnits 512 = some 16 by rfl,span,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def] at step
  obtain ⟨ls,eq,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases step
  swap
  · refine ⟨rfl,?_⟩
    rintro (bad | ⟨(_|_|k),(_|_|j),b,hit⟩) <;> first | cases bad | simp [meetEv] at hit
  refine ⟨rfl,fun _ => ⟨told,Nat.pair 512 0,told.own 2,told.own 4,pick.num 0 != 0,
    [.acc ⟨rectangle t.1 0 128 512,.rmw .weak (.dealloc (rank t) 0 16) none (told.own 3)⟩],.inr ⟨rfl,_,rfl⟩,?_,?_⟩⟩
  · intro b hb
    cases List.mem_singleton.mp hb
    exact ⟨rfl,rfl,by simp [mem_rectangle]⟩
  simp only [Env.peerWait,pa,Option.isSome_some,Bool.and_true,h.side,h.leads t zero,decide_eq_true_eq] at eq ⊢
  split at eq <;> cases eq <;> simp only [*,↓reduceIte] <;> rfl

theorem leave_stage (h : Contract ℓ text.program) (zero : kind t = 0) (line : pc = 875 ∨ pc = 888)
    (v : Took Eₜ s (callAt t (farewell t pc) (data s)) r z)
    (live : r.fails = false ∨ ∃ k j : Nat, ∃ b : Access Loc Empty .thread, (r.own[k]?).bind (·[j]?) = some (.acc b)) :
    (t.2.val = 0 → ∃ x, (r.own[2]?).bind (·[0]?) = some (.acc
      ⟨[.alloc (2 * pair t) 2],.rmw .weak (leaveOp pc (rank t)) none x⟩)) ∧
    ∀ k j (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) →
      (∀ u, Loc.alloc u 2 ∈ b.fp → b.op.writes → t.2.val = 0 ∧ u = 2 * pair t ∧ k = 2 ∧ j = 0 ∧
        ∃ x, b = ⟨[.alloc u 2],.rmw .weak (leaveOp pc (rank t)) none x⟩) ∧
      (b.op.blocks →
        (k = 1 ∧ ∃ sm v, b = ⟨[(Eₜ).meet full s.meets],.read sm (.wait (.reached 32)) v⟩) ∨
        k = (if t.2.val = 0 then 3 else 2) ∧ ∃ y,
          b = ⟨[.alloc (2 * pair t) 2],.read .weak (.wait (leaveTest pc (1 - rank t))) y⟩) := by
  obtain ⟨told,key,x,y,blk,rest,_,safe,eq⟩ := (leave_record h zero line v).2 live
  rw [eq]
  constructor
  · intro lead
    rw [ite_eq_left lead]
    exact ⟨x,rfl⟩
  intro k j b hit
  by_cases lead : t.2.val = 0
  all_goals
    cases blk <;> rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [syncEvs,meetEv,lead,peers (by rw [h.threads])] at hit
    all_goals first
      | (subst b; simp [env_meet,lead,Op.blocks,Op.writes])
      | (obtain ⟨bl,_,no⟩ := safe b (List.mem_of_getElem? hit); simp [bl,no])

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.leave_record
