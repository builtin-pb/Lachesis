import Proofs.Snapshot.Fp8Gemm.Defined.Resolve
import Proofs.Snapshot.Fp8Gemm.Defined.Tiles

/-! # Parameters, tensor maps and cache policies

What these instructions name does not depend on the visit: a word of the parameters, a map the launch placed, the
policy the launch provides. -/
namespace Lachesis.Gemm.Defined
open Front Project Project.Defined Flow

set_option maxRecDepth 64000
set_option maxHeartbeats 20000000

/-- The window of the CTA of rank `r`, and one value for each other leaf. -/
def windowed (r n v : Nat) : Nat := if v = windowVar then r * PTX.ctaSharedWindow else n

/-- The value of register `d` at line `p`, where register 10 holds the block's address. -/
noncomputable def held (p d : Nat) (test : Nat → Bool) : Bool := decide (0 < p ∧ p ≤ 1853) &&
  (resolve program.body [1852] p [10] 20 d).any fun t => (List.range 4).all fun r => test (t.eval (windowed r 262144))

/-- The word a load of the parameters names, the map a prefetch names, and the policy an instruction uses. -/
noncomputable def fixed (l : Flow.Line) (p : Nat) : Bool := match l.2 with
  | .ld _ (.sp .param) k ds (.imm x) => Warp.slotAt 262144 program k ds.length x
  | .ld _ (.sp .param) k ds (.disp d 64 off) => held p d fun n =>
      decide (0 ≤ off ∧ n + off.toNat < 2^64) && Warp.slotAt 262144 program k ds.length (n+off.toNat)
  | .prefetchMap (.disp d 64 0) => held p d fun n => [128,384,1408,1664].any fun off => n == block program + off
  | .policy (.reg d) => held p d fun n => n == 1152921504606846976
  | .ld _ (.sp .param) .. | .prefetchMap _ | .policy _ => false
  | _ => true

theorem fixes : program.body.zipIdx.all (fun (l,p) => fixed l p) = true := by by_reduction

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {k : Nat} {g : Guard Nat}
local notation "S" => Trace.st (v.run t) k
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable (live : k ≤ (runs t).length) (good : ∀ j < k, Ready ((ℓ.prog program).env t) ((v.run t).st j))
include live good

theorem read {ends : List Nat} {n d q : Nat} {leaf : List Nat} {tm : Flow.Term}
    (ht : resolve program.body ends q leaf 20 d = some tm) (pc : (S).pc = q)
    (leaves : ∀ r ∈ leaf, (S).regs r = some n) (free : windowVar ∉ leaf) :
    (S).regs d = some (tm.eval (windowed (ℓ.clusters.rank t.1) n)) :=
  resolve.sound (e := Eₜ) (x := v.run t) (by rw [v.start]; rfl) live good (Traffic.config h (u := t.1) (t := t.2)).small rfl pc
    (fun r hr => by rw [leaves r hr,windowed,ite_eq_right (by rintro rfl; exact free hr)]) _ _ ht

theorem held.read {d : Nat} {test : Nat → Bool} (ok : held (S).pc d test) : ∃ n, (S).regs d = some n ∧ test n := by
  obtain ⟨where',ok⟩ := Bool.and_eq_true_iff.mp ok
  have where' := of_decide_eq_true where'
  obtain ⟨tm,ht,ok⟩ := (Option.any_eq_true _ _).mp ok
  exact ⟨_,Defined.read v live good ht rfl (fun r hr => by cases List.mem_singleton.mp hr; exact Tile.blockAt v live where'.1 where'.2)
    (by decide),List.all_eq_true.mp ok _ (List.mem_range.mpr (h.rank_lt t.1))⟩

omit live good in
theorem named {L : Type} {e : Env Nat L} {s : State} {a : Src Nat} {n : Nat} (val : s.val e a = some n)
    (placed : (e.tmap n).isSome) : Can e s (.prefetchMap a) := by
  refine Barriers.Operands.existsStep (c := ()) ?_
  simp [Instr.step,val,placed,guard]

omit live good in
theorem shifted {e : Env Nat Loc} {s : State} {d n : Nat} {off : Int} (val : s.regs d = some n) (pos : 0 ≤ off) (lt : n + off.toNat < 2^64) :
    s.val e (.disp d 64 off) = some (n+off.toNat) := by
  change ((s.regs d).map fun v => ofInt 64 (v+off)) = _
  rw [val]
  refine congrArg some ?_
  unfold ofInt
  dsimp only
  omega

theorem parameter {o w ds a'} 
    (site : program.body[(S).pc]? = some (g,.ld o (.sp .param) w ds a')) : Can Eₜ (S) (.ld o (.sp .param) w ds a') := by
  have ok := List.all_eq_true.mp fixes _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  cases a' with
  | imm x => exact Barriers.Operands.load (x := x) rfl (Warp.slotAt.footprint ok)
  | reg d => exact absurd ok Bool.false_ne_true
  | shared d => exact absurd ok Bool.false_ne_true
  | disp d q off =>
    dsimp only [fixed] at ok
    split at ok <;> rename_i eq
    · cases eq
    · cases eq
      obtain ⟨n,val,ok⟩ := held.read v live good ok
      obtain ⟨small,field⟩ := Bool.and_eq_true_iff.mp ok
      have small := of_decide_eq_true small
      refine Barriers.Operands.load (x := n+off.toNat) ?_ (Warp.slotAt.footprint field)
      exact shifted val small.1 small.2
    all_goals first | cases ok | cases eq
    exact (‹∀ (o' : Strength Rd) (w' : Nat) (ds' : List Nat) (a : Src Nat), Instr.ld o (.sp .param) w ds (.disp d q off) =
      Instr.ld o' (.sp .param) w' ds' a → False› _ _ _ _ rfl).elim

theorem fetched {a'} (site : program.body[(S).pc]? = some (g,.prefetchMap a')) : Can Eₜ (S) (.prefetchMap a') := by
  have ok := List.all_eq_true.mp fixes _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  dsimp only [fixed] at ok
  split at ok <;> rename_i eq
  all_goals try first | cases ok | (cases eq; done)
  · obtain rfl := Instr.prefetchMap.inj eq
    obtain ⟨n,val,ok⟩ := held.read v live good ok
    obtain ⟨off,mem,ok⟩ := List.any_eq_true.mp ok
    obtain rfl := beq_iff_eq.mp ok
    have placed : ((Eₜ).tmap (block program + off)).isSome := by
      have m := h.maps
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact Option.isSome_of_eq_some m.2.1
      · exact Option.isSome_of_eq_some m.2.2.2.1
      · exact Option.isSome_of_eq_some m.2.2.2.2.2.1
      exact Option.isSome_of_eq_some m.2.2.2.2.2.2
    have bound : block program + off < 2^64 := by
      rw [Traffic.block_eq]
      have := (by decide : ∀ o ∈ [128,384,1408,1664], o < 2000) off mem
      unfold paramGeneric
      omega
    have value := shifted (e := Eₜ) (off := 0) val le_rfl bound
    exact named value placed
  rename_i no
  exact (no _ rfl).elim

theorem policed {a'} (same : (S).policies = cachePolicies)
    (site : program.body[(S).pc]? = some (g,.policy a')) : Can Eₜ (S) (.policy a') := by
  have ok := List.all_eq_true.mp fixes _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  cases a' with
  | reg d =>
    obtain ⟨n,val,ok⟩ := held.read (test := fun n => n == 1152921504606846976) (d := d) v live good ok
    obtain rfl := beq_iff_eq.mp ok
    refine Barriers.Operands.existsStep (c := ()) ?_
    simp [Instr.step,TState.val,val,same,cachePolicies,guard]
  | _ => exact absurd ok Bool.false_ne_true

end Lachesis.Gemm.Defined
