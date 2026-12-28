import Kernels.FA4SplitContext.CorrRules

/-! # Discarding stretches that cannot affect the live registers -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow
open Combine.Control (targets)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {s z : State} {i n m pc j x v : Nat} {b : Regs} {ds : List Nat}

def away (ds : List Nat) (op : Instr Reg) : Bool :=
  !op.dsts.any (ds.contains ·)

theorem preserved {op : Instr Reg} (key : b.map Prod.fst = ds) (kn : Knows s b)
    (keep : ∀ d ∉ op.dsts, z.regs d = s.regs d) (clear : away ds op) : Knows z b := by
  intro x w hx
  rw [keep x ?_]
  · exact kn hx
  intro out
  have bad : ds.contains x := by
    rw [← key,List.contains_iff_mem]
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hx
    rw [eq]; simp
  unfold away at clear
  rw [List.any_eq_true.mpr ⟨_,out,bad⟩] at clear
  contradiction

noncomputable def zone (lo hi : Nat) (ds : List Nat) : Bool :=
  decide (lo ≤ hi ∧ hi ≤ 5309) &&
    (List.range' lo (hi-lo)).all (fun p =>
      let op := (forward.line p).2
      clean op && away ds op &&
        (targets p 5311 op).all (fun q => (lo ≤ q && q ≤ hi) || q == 5311))

variable (ht : t.1.val = 1)
include ht

def Check (P : State → Prop) (H : History c S p f a) (t : S.Thread) (n pc : Nat) (b : Regs) : Prop :=
  ∀ ⦃s : State⦄, s.pc = pc → Knows s b → P s → ∀ ⦃i m z⦄, m ≤ n → Route H t i s m z →
    Fits c (S.prog.env t) z

theorem through {P : State → Prop}
    (valid : ∀ {s : State} {r y}, pc ≤ s.pc → s.pc < j → P s → Next (S.prog.env t) s r y → P y)
    (key : b.map Prod.fst = ds) (clear : zone pc j ds)
    (next : Check P H t n j b) : Check P H t n pc b := by
  obtain ⟨lim,ok⟩ := Bool.and_eq_true_iff.mp clear
  obtain ⟨le,top⟩ := of_decide_eq_true lim
  intro s eq kn init i m z lm path
  have lo := eq.ge
  have up := eq.le.trans le
  clear eq
  induction path with
  | done =>
    rename_i i s
    rcases up.eq_or_lt with eq|lt
    · exact next eq kn init (Nat.zero_le _) (.done i s)
    have check := List.all_eq_true.mp ok s.pc (List.mem_range'_1.mpr ⟨lo,by omega⟩)
    simp only [Bool.and_eq_true] at check
    exact clean_fits ((Tile.text H ht).code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))) check.1.1
  | @step i s m z y r h vis rest ih =>
    rcases up.eq_or_lt with eq|lt
    · exact next eq kn init lm (.step h vis rest)
    have check := List.all_eq_true.mp ok s.pc (List.mem_range'_1.mpr ⟨lo,by omega⟩)
    simp only [Bool.and_eq_true] at check
    have line := (Tile.text H ht).code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))
    obtain ⟨mem,keep⟩ := Tile.edge H ht line h
    have ok' := List.all_eq_true.mp check.2 _ mem
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok'
    rcases ok' with ⟨bot,hi⟩|end_
    · exact ih (preserved key kn keep check.1.2) (valid lo lt init h) (Nat.le_of_succ_le lm) bot hi
    exact end_code ht end_ rest

theorem skip (key : b.map Prod.fst = ds) (clear : zone pc j ds)
    (next : Proof H t n j b) : Proof H t n pc b := by
  intro s eq kn
  exact through ht (P:=fun _ => True) (fun _ _ _ _ => trivial) key clear
    (fun _ pc k _ => next pc k) eq kn trivial

theorem halt : Proof H t n 5306 b := by
  intro s eq kn i m z lm path
  have line : (S.prog.env t).code[s.pc]? =
      some (none,.bar (.imm 2) (.imm 416) .arrive) := by rw [eq]; exact (Tile.text H ht).code rfl
  cases path with
  | done => exact clean_fits line rfl
  | @step _ _ _ _ y _ h _ rest =>
    have next := (Tile.edge H ht line h).1
    simp only [targets,eq,List.mem_cons,List.not_mem_nil,or_false] at next
    rcases next with now|end_
    · have exit : (S.prog.env t).code[y.pc]? = some (none,.exit) := by
        rw [now]; exact (Tile.text H ht).code rfl
      cases rest with
      | done => exact clean_fits exit rfl
      | step h' _ tail =>
        have valid := Combine.Control.real h' (by
          refine ⟨⟨[[.exit]],[]⟩,{y with pc:=(S.prog.env t).code.length},?_⟩
          unfold Valid
          rw [exit]
          exact ⟨.all,.all,rfl⟩)
        obtain ⟨_,_,st⟩ := took exit rfl valid
        cases st
        exact end_code ht (by
          change (S.prog.env t).code.length = 5311
          rw [(Tile.code H ht).1,forward.body]; simp) tail
    exact end_code ht end_ rest

end Lachesis.FA4SplitContext.Corr
