import Kernels.FA4SplitContext.PrepareFields
import Kernels.FA4SplitContext.CorrNeed
import Kernels.FA4SplitContext.CorrEntry
import Kernels.FA4SplitContext.TileLayout
import Kernels.FA4SplitContext.Tile

/-! # Reaching F4196

Use the liveness certificate up to the initial guard. The only
numerical facts used before then are the three fixed parameters. -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow
open Combine.Control (targets real)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {s z : State} {i n m pc j x v : Nat} {b : Regs} {ds : List Nat}

abbrev Warm (H : History c S p f a) := Check Ready H

theorem pick (slot : x ∈ need pc) (next : ∀ w, Warm H t n pc ((x,w)::b)) :
    Warm H t n pc b := by
  intro s eq kn ready
  obtain ⟨w,hw⟩ := ready x (by rwa [eq])
  refine next w eq ?_ ready
  intro d y hy
  rw [List.lookup_cons] at hy
  split at hy
  · rename_i he
    cases hy
    rwa [beq_iff_eq.mp he]
  exact kn hy

theorem saved (next : Proof H t n pc b) : Warm H t n pc b :=
  fun _ eq kn _ => next eq kn

variable (ht : t.1.val = 1)
include ht

theorem scan (lo : 3321 ≤ pc) (hi : j ≤ 3492)
    (key : b.map Prod.fst = ds) (clear : zone pc j ds)
    (next : Warm H t n j b) : Warm H t n pc b :=
  through ht (fun bot top data run => advance H ht (lo.trans bot) (top.trans_le hi) data run) key clear next

theorem arg {idx : Nat} (bounded : 3321 ≤ pc ∧ pc < 3492)
    (choice : idx = 16 ∧ v = 16 ∨ idx = 17 ∧ v = c.batch ∨ idx = 18 ∧ v = c.splits)
    (code : forward.line pc = (none,.ld .weak (.sp .param) 4 [x] (.imm (2^18*(idx+1)))))
    (next : Warm H t n (pc+1) ((x,v)::b)) :
    Warm H t n pc b := by
  intro s eq kn ready i m z le path
  have idx' : idx ∈ [16,17,18] := by simp; omega
  have mem := (Tile.layout H ht).args idx idx'
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch (Tile.text H ht) (Nat.blt_eq.mpr (by omega)) code
  let op : Instr Reg := .ld .weak (.sp .param) 4 [x] (.imm (2^18*(idx+1)))
  have action (u : Told) (d : Pick) :
      Instr.step (S.prog.env t) s u d op = some
        (⟨[[.acc ⟨Tile.params t idx,.read .weak .ret (u.own 0)⟩]],[]⟩,
         (s.set x ((u.own 0).loaded 4 (d.num 0))).adv) := by
    simp only [op,Instr.step,loadStep,TState.val,List.length_singleton,
      Env.elems_one,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  cases path with
  | done => exact clean_fits line rfl
  | step h vis rest =>
    have after := advance H ht (by omega) (by omega) ready h
    have can : Can (S.prog.env t) s op := ⟨.all,.all,_,_,action .all .all⟩
    have actual := real h (can.valid line rfl)
    obtain ⟨u,d,h⟩ := took line rfl actual
    rw [action] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨e,read⟩ := vis (k:=0) (j:=0) rfl
    have arg : S.launches[t.1].d.params[idx]? = some (argVar forward.program idx) := by
      rw [Tile.second H ht,Tile.kernel H]
      exact (Tile.arg_info idx').1
    have value : (u.own 0).loaded 4 (d.num 0) = v := by
      rw [H.param_load arg read,Tile.second H ht,Val.loaded,Nat.mod_eq_of_lt (Prepare.field_small _ _ _)]
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h16,h17,h18,_⟩ := H.contract.forwardArgs
      rw [Nat.field,pow_zero,Nat.div_one]
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [h16]; rfl
      · rw [h17]; exact Nat.mod_eq_of_lt (H.contract.batch_le.trans_lt (by decide))
      · rw [h18]; exact Nat.mod_eq_of_lt (H.contract.splits_bounds.2.trans_lt (by decide))
    rw [value] at rest after
    exact next (at_.set x v).next.pc (kn.add x v) after (Nat.le_of_succ_le le) rest

theorem write (bounded : 3321 ≤ pc ∧ pc < 3492) (bound : Nat.blt pc 5309)
    (code : forward.line pc = (none,.alu o x as))
    (src : vals 0 b as = some ns) (len : as.length = o.arity)
    (sure : o.unspec ns = none) (eval : o.apply ns = v)
    (next : Warm H t n (pc+1) ((x,v)::b)) : Warm H t n pc b := by
  intro s eq kn ready i m z le path
  have text := Tile.text H ht
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch text bound code
  cases path with
  | done => exact clean_fits line rfl
  | step h _ rest =>
    have valid := real h ((alu_can text at_ src len ((gives_apply sure).2 eval.symm)).valid line rfl)
    obtain ⟨_,w,gives,hy⟩ := alu_did text at_ src len (took line rfl valid)
    rw [(gives_apply sure).1 gives,eval] at hy
    exact next hy.pc hy.kn (advance H ht (by omega) (by omega) ready h) (Nat.le_of_succ_le le) rest


theorem test (bounded : 3321 ≤ pc ∧ pc < 3492) (bound : Nat.blt pc 5309)
    (code : forward.line pc = (some (x,true),.bra j))
    (yes : Proof H t n j b)
    (no : Warm H t n (pc+1) b) : Warm H t n pc b := by
  intro s eq kn ready i m z le path
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch (Tile.text H ht) bound code
  cases path with
  | done => exact clean_fits line rfl
  | @step _ _ _ _ y _ h _ rest =>
    obtain ⟨jump,keep⟩ := Tile.edge H ht line h
    simp only [targets,eq,List.mem_cons,List.not_mem_nil,or_false] at jump
    have data : Knows y b := by
      intro d w hh
      rw [keep d (by simp [Instr.dsts])]
      exact kn hh
    rcases jump with past|go|end_
    · exact no past data (advance H ht (by omega) (by omega) ready h) (Nat.le_of_succ_le le) rest
    · exact yes go data (Nat.le_of_succ_le le) rest
    exact end_code ht end_ rest


end Lachesis.FA4SplitContext.Corr
