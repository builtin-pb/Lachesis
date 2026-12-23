import Proofs.Snapshot.Fp8Cast.Script
import Proofs.Snapshot.Shared.Decode.Parse
import Proofs.Kit.Input
import Proofs.Kit.Host

/-! # Where the kernel's addresses point

A block's shared memory is one row of bytes, `in_sh`, `out_sh`, the four mbarriers and `staging` end to end, so a byte
is named by its address (`sh`), as a byte of global memory is (`gl`). -/

namespace Lachesis.Cast
open Front Flow Pipeline

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem shared_layout : (program.V.vars.filter (·.space == .shared)).map (fun v => (v.base,v.size,v.align)) =
    [(1024,16384,128),(17408,8192,128),(25600,32,8),(25632,16,4)] := by by_reduction
theorem names_apart : ((program.V.vars.filter (·.space == .shared)).map (·.name)).Nodup := by decide +kernel
theorem all_names : (program.V.vars.map (·.name)).Nodup := by decide +kernel
theorem no_ext : program.ext = none := by by_reduction
theorem others : program.V.vars.filter (·.space != .shared) = program.params := by by_reduction
theorem param_layout : program.params.map (fun v => (v.base,v.size,v.align)) =
    [(262144,8,8),(524288,8,8),(786432,8,8),(1048576,8,8),(1310720,8,8),(1572864,8,8),(1835008,8,8)] := by by_reduction
theorem sregs : program.sregs = [.ctaid .x,.tid .x] := by by_reduction
theorem single : program.peers = false ∧ program.paired = false := ⟨by by_reduction,by by_reduction⟩
theorem dirs : program.dirs = [.maxntid (128,1,1)] := by by_reduction

theorem four : ∃ a b c s, program.V.vars.filter (·.space == .shared) = [a,b,c,s] ∧ [a.name,b.name,c.name,s.name].Nodup ∧
    (a.space = .shared ∧ b.space = .shared ∧ c.space = .shared ∧ s.space = .shared) ∧
    (a.base,a.size,a.align) = (1024,16384,128) ∧ (b.base,b.size,b.align) = (17408,8192,128) ∧
    (c.base,c.size,c.align) = (25600,32,8) ∧ (s.base,s.size,s.align) = (25632,16,4) := by
  have h := shared_layout
  have n := names_apart
  have sp : ∀ v ∈ program.V.vars.filter (·.space == .shared), v.space = .shared := fun v hv => by simpa using (List.mem_filter.mp hv).2
  revert h n sp
  generalize program.V.vars.filter (·.space == .shared) = l
  intro h n sp
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨s,_|_⟩⟩⟩⟩ <;> simp at h
  exact ⟨a,b,c,s,rfl,n,by simpa using sp,by simpa using h.1,by simpa using h.2.1,by simpa using h.2.2.1,by simpa using h.2.2.2⟩

/-- The byte at shared address `a` of block `u`. -/
noncomputable def sh (u a : Nat) : Loc := (program.V.locate u 0 .shared 1 a).getD (.meet 0 0 0)

/-- The byte at global address `a`. -/
def gl (ℓ : KLaunch) (a : Nat) : Loc := (ℓ.allocLoc 1 a).getD (.heap 0 0)

private theorem locate_eq : ∃ x b c s : String, [x,b,c,s].Nodup ∧ ∀ u t al a : Nat, program.V.locate u t .shared al a =
    if 1024 ≤ a ∧ a < 17408 ∧ 128 % al = 0 ∧ (a - 1024) % al = 0 then some (.byte x (some (u,none)) (a - 1024))
    else if 17408 ≤ a ∧ a < 25600 ∧ 128 % al = 0 ∧ (a - 17408) % al = 0 then some (.byte b (some (u,none)) (a - 17408))
    else if 25600 ≤ a ∧ a < 25632 ∧ 8 % al = 0 ∧ (a - 25600) % al = 0 then some (.byte c (some (u,none)) (a - 25600))
    else if 25632 ≤ a ∧ a < 25648 ∧ 4 % al = 0 ∧ (a - 25632) % al = 0 then some (.byte s (some (u,none)) (a - 25632)) else none := by
  obtain ⟨x,b,c,s,h,n,⟨h1,h2,h3,h4⟩,hx,hb,hc,hs⟩ := four
  simp only [Prod.mk.injEq] at hx hb hc hs
  refine ⟨x.name,b.name,c.name,s.name,n,fun u t al a => ?_⟩
  unfold Vars.locate
  rw [h]
  simp only [List.findSome?,h1,h2,h3,h4,hx,hb,hc,hs,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]
  split_ifs <;> simp_all

/-- An address below or past the four variables names nothing. -/
theorem locate_shared {u t al a : Nat} {l : Loc} (h : program.V.locate u t .shared al a = some l) :
    (1024 ≤ a ∧ a < 25648) ∧ l = sh u a := by
  obtain ⟨x,b,c,s,-,eq⟩ := locate_eq
  unfold sh
  rw [eq] at h ⊢
  split_ifs at h <;> cases h <;> refine ⟨by omega,?_⟩ <;> simp only [Nat.mod_one,and_true] <;> split_ifs <;> first | rfl | omega

theorem locate_sh {u t a : Nat} (h : 1024 ≤ a ∧ a < 25648) : program.V.locate u t .shared 1 a = some (sh u a) := by
  obtain ⟨x,b,c,s,-,eq⟩ := locate_eq
  unfold sh
  rw [eq,eq]
  simp only [Nat.mod_one,and_true]
  split_ifs <;> first | rfl | omega

/-- What an aligned access needs of a shared address. -/
def Aligned (al a : Nat) : Prop :=
  1024 ≤ a ∧ a < 25600 ∧ al ∈ [1,2,16] ∧ a % al = 0 ∨ 25600 ≤ a ∧ a < 25632 ∧ al = 8 ∧ a % 8 = 0 ∨
    25632 ≤ a ∧ a < 25648 ∧ al = 4 ∧ a % 4 = 0

theorem locate_aligned {u t al a : Nat} (h : Aligned al a) : (program.V.locate u t .shared al a).isSome := by
  obtain ⟨x,b,c,s,-,eq⟩ := locate_eq
  rw [eq]
  rcases h with ⟨h1,h2,h3,h4⟩|⟨h1,h2,rfl,h4⟩|⟨h1,h2,rfl,h4⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h3
    rcases h3 with rfl|rfl|rfl <;> split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

theorem sh_inj {u v a b : Nat} (ha : 1024 ≤ a ∧ a < 25648) (hb : 1024 ≤ b ∧ b < 25648) (same : sh u a = sh v b) :
    u = v ∧ a = b := by
  obtain ⟨x,y,c,s,n,eq⟩ := locate_eq
  have h := (locate_sh (u := u) (t := 0) ha).trans ((congrArg some same).trans (locate_sh (u := v) (t := 0) hb).symm)
  rw [eq,eq] at h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,List.nodup_nil,and_true] at n
  simp only [Nat.mod_one,and_true] at h
  split_ifs at h <;> simp only [Option.some.injEq,Loc.byte.injEq,Prod.mk.injEq,and_true] at h <;>
    first | omega | (exfalso; simp_all)

end Lachesis.Cast
