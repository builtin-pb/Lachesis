import Tests.StrongWords
import Proofs.Kit.Finish
import Proofs.Kit.Warp.Later
import Proofs.Kit.LemLast
import Proofs.Kit.Walk

/-!
# A barrier that fails lets nothing past it (D-UB)

A thread goes past no line that fails and holds what follows it until it completes (`Fails`, `Instr.holds`): a `trap`, and
a CTA barrier's `.sync` or `.red`, before whose completion "no new memory access is requested by this thread" (S:26714–26716).

* `flag_clean`: the first thread of a CTA stores 1 to a shared word before a `bar.sync`; every thread loads it and branches on
  it to one of two `bar.sync` lines; past the first of these the first thread stores 2. No launch of one CTA of up to 1,024
  threads is undefined. A lane could leave the common way only by loading the 2, and it would then fail the very barrier that
  the 2 follows. Without the barrier's clause that failure would be its own cause (`litmus/collectives/
  flag-behind-bar-sync-chooses-next-barrier`, undefined before the clause).
* `arrive_undefined`: a barrier's `.arrive` waits for no other warp (S:26705–26708) and holds nothing after it, so a store past
  an arrival at two lines still counts and supplies the load that sent the lanes there. If it held what follows, none would.
  `count_undefined` is the same for an arrival that fails on its own count, its `.sync` twin clean by the search.
* That a rendezvous without the sentence holds nothing is `LoadBuffering.more_faults`' `ldmatrix` case; that the clause is for
  instructions the thread executes, `ProductionCycles.unset_guard`.
-/

namespace Lachesis.BarrierCycles

open Lachesis.Front Lachesis.Exec Runner

private def arriving := (testOf (include_str "../../litmus/collectives/load-buffering-into-bar-arrive-at-two-lines.litmus")).toOption.get
  (by native_decide)
private def arrival := (arriving.sample "undefined").get (by native_decide)

/-- **Past an arrival that fails, later stores count.** -/
theorem arrive_undefined : (arrival.2.prog arriving.R.d).Undefined := arriving.certified arrival (by native_decide)

private def counting := (testOf (include_str "../../litmus/collectives/load-buffering-into-barrier-arrive-unset-count.litmus")).toOption.get
  (by native_decide)
private def count := (counting.sample "undefined").get (by native_decide)

/-- So they do past one that fails on its own count, before any meeting. -/
theorem count_undefined : (count.2.prog counting.R.d).Undefined := counting.certified count (by native_decide)

/-! ## The flag -/

def text : String := ".version 9.0
.target sm_90
.address_size 64

.visible .entry flag()
{
	.reg .pred 	%p<3>;
	.reg .b32 	%r<3>;
	.shared .align 4 .u32 x;

	mov.u32 	%r1, %tid.x;
	setp.ne.s32 	%p1, %r1, 0;
	@%p1 bra 	$A;
	st.shared.u32 	[x], 1;
$A:
	bar.sync 	0;
	ld.shared.u32 	%r2, [x];
	setp.ne.s32 	%p2, %r2, 1;
	@%p2 bra 	$L;
	bar.sync 	0;
	@%p1 bra 	$E;
	st.shared.u32 	[x], 2;
$E:
	ret;
$L:
	bar.sync 	0;
	ret;
}
"

/-- The code (`%tid.x` in register 0): line 4 the first barrier, line 5 the load, lines 8 and 12 the two second ones. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 1 [.reg 0]), (none, .alu (.setp .ne 32 true) 2 [.reg 1, .imm 0]), (some (2, true), .bra 4),
   (none, .st .weak (.sp .shared) 4 (.shared 1024) [.imm 1]), (none, .bar (.imm 0) (.imm 0) .sync),
   (none, .ld .weak (.sp .shared) 4 [3] (.shared 1024)), (none, .alu (.setp .ne 32 true) 4 [.reg 3, .imm 1]),
   (some (4, true), .bra 12), (none, .bar (.imm 0) (.imm 0) .sync), (some (2, true), .bra 11),
   (none, .st .weak (.sp .shared) 4 (.shared 1024) [.imm 2]), (none, .exit), (none, .bar (.imm 0) (.imm 0) .sync),
   (none, .exit), (none, .exit)]

def x4 : List Loc := (List.range 4).map (.byte "x" (some (0, none)))

theorem decoded : checkText text body [.tid .x] [] = true := by native_decide
theorem decoded_x : (decodeKernelText text).toOption.map (fun d =>
    (d.ext, (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 1024).isSome,
      (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j))) = some (none, true, some x4) := by
  native_decide

def e : StepOut Loc := ⟨[], []⟩
def st (n : Nat) : StepOut Loc := ⟨[[.acc ⟨x4, .write .weak n⟩]], []⟩
def ld (v : Val) : StepOut Loc := ⟨[[.acc ⟨x4, .read .weak .ret v⟩]], []⟩
def ex : StepOut Loc := ⟨[[.exit]], []⟩

/-- The records before the first barrier: thread 0's with its store. -/
def pre (t : Nat) : List (StepOut Loc) := if t = 0 then [e, e, e, st 1] else [e, e, e]

/-- The records from the first barrier on, the load's value `v`. -/
def mid (env : Env Reg Loc) (v : Val) (i : Offers) (u0 w0 u w : Val) : List (StepOut Loc) := [barRec env 0 4 i u0 w0 u w, ld v]

/-- A barrier's offers name another line or barrier. -/
def Bad (c : Nat) (i : Offers) : Prop := (i.all (·.site == c) && i.all (·.arg == 0)) = false

/-- **The code's annotation**, for the thread whose `%tid.x` is `t`: its records so far and the registers later lines read. At a
barrier's line the thread is before its meeting. Line 15 is the end of the code: the exited state, or the one after a barrier
whose meeting failed. -/
def ann (env : Env Reg Loc) (t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => s.meets = 0 ∧ rs = [] ∧ s.regs 0 = some t
  | 1, s, rs => s.meets = 0 ∧ rs = [e] ∧ s.regs 1 = some t
  | 2, s, rs => s.meets = 0 ∧ rs = [e, e] ∧ s.regs 2 = some (if t = 0 then 0 else 1)
  | 3, s, rs => s.meets = 0 ∧ t = 0 ∧ rs = [e, e, e] ∧ s.regs 2 = some 0
  | 4, s, rs => s.meets = 0 ∧ s.regs 2 = some (if t = 0 then 0 else 1) ∧ rs = pre t
  | 5, s, rs => s.meets = 1 ∧ s.regs 2 = some (if t = 0 then 0 else 1) ∧
      ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 4 i u0 w0 u w]
  | 6, s, rs => s.meets = 1 ∧ s.regs 2 = some (if t = 0 then 0 else 1) ∧
      ∃ i u0 w0 u w v n, Loaded 4 v n ∧ s.regs 3 = some n ∧ rs = pre t ++ mid env v i u0 w0 u w
  | 7, s, rs => s.meets = 1 ∧ s.regs 2 = some (if t = 0 then 0 else 1) ∧
      ∃ i u0 w0 u w v n, Loaded 4 v n ∧ s.regs 4 = some (if n % 2 ^ 32 = 1 then 0 else 1) ∧ rs = pre t ++ mid env v i u0 w0 u w ++ [e]
  | 8, s, rs => s.meets = 1 ∧ s.regs 2 = some (if t = 0 then 0 else 1) ∧ ∃ i u0 w0 u w v,
      rs = pre t ++ mid env v i u0 w0 u w ++ [e, e]
  | 9, s, rs => s.regs 2 = some (if t = 0 then 0 else 1) ∧ ∃ i u0 w0 u w v j u1 w1 u' w',
      rs = pre t ++ mid env v i u0 w0 u w ++ [e, e] ++ [barRec env 1 8 j u1 w1 u' w']
  | 10, s, rs => t = 0 ∧ ∃ i u0 w0 u w v j u1 w1 u' w',
      rs = pre t ++ mid env v i u0 w0 u w ++ [e, e] ++ [barRec env 1 8 j u1 w1 u' w', e]
  | 11, s, rs => ∃ i u0 w0 u w v j u1 w1 u' w',
      rs = pre t ++ mid env v i u0 w0 u w ++ [e, e] ++ [barRec env 1 8 j u1 w1 u' w', e] ++ if t = 0 then [st 2] else []
  | 12, s, rs => s.meets = 1 ∧ ∃ i u0 w0 u w v n, Loaded 4 v n ∧ n % 2 ^ 32 ≠ 1 ∧
      rs = pre t ++ mid env v i u0 w0 u w ++ [e, e]
  | 13, s, rs => ∃ i u0 w0 u w v n j u1 w1 u' w', Loaded 4 v n ∧ n % 2 ^ 32 ≠ 1 ∧
      rs = pre t ++ mid env v i u0 w0 u w ++ [e, e] ++ [barRec env 1 12 j u1 w1 u' w']
  | 15, _, rs => (∃ i u0 w0 u w v j u1 w1 u' w',
      (rs = pre t ++ mid env v i u0 w0 u w ++ [e, e] ++ [barRec env 1 8 j u1 w1 u' w', e] ++ (if t = 0 then [st 2] else []) ++ [ex] ∨
        (∃ n, Loaded 4 v n ∧ n % 2 ^ 32 ≠ 1) ∧ rs = pre t ++ mid env v i u0 w0 u w ++ [e, e] ++ [barRec env 1 12 j u1 w1 u' w', ex])) ∨
      (∃ i, Bad 4 i ∧ rs = pre t ++ [badRec env 0 4 i]) ∨ ∃ i u0 w0 u w v j,
        Bad 8 j ∧ rs = pre t ++ mid env v i u0 w0 u w ++ [e, e] ++ [badRec env 1 8 j] ∨
        (∃ n, Loaded 4 v n ∧ n % 2 ^ 32 ≠ 1) ∧ Bad 12 j ∧ rs = pre t ++ mid env v i u0 w0 u w ++ [e, e] ++ [badRec env 1 12 j]
  | _, _, _ => False

/-- The annotation at the state's line, no line past the exited one. -/
def A (env : Env Reg Loc) (t : Nat) (s : TState Reg) (rs : List (StepOut Loc)) : Prop := s.pc ≤ 15 ∧ ann env t s.pc s rs

/-- The lines left. -/
def μ (s : TState Reg) : Nat := 15 - s.pc

theorem differ {a b : Nat} (hb : b < 2 ^ 32) :
    AluOp.apply (.setp .ne 32 true) [a, b] = if a % 2 ^ 32 = b then 0 else 1 := by
  have ha := Nat.mod_lt a (show 0 < 2 ^ 32 by norm_num)
  simp only [AluOp.apply, Nat.mod_eq_of_lt hb, Cmp.on, Cmp.test, toInt]
  generalize a % 2 ^ 32 = a at *
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    split_ifs <;> simp_all <;> omega

section Thread
variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.tid .x] []) (hs : env.bytes (.sp .shared) 4 4 (env.window + 1024) = some x4)
include hk hD hs

set_option maxHeartbeats 2000000 in
/-- **The annotation holds of every run.** -/
theorem annot (ht : vals (.tid .x) < 2 ^ 32) : Annot env (A env (vals (.tid .x))) μ := by
  have hcode := hk.code_is hD
  refine ⟨⟨by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hle, hA⟩ hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases hb : k = 4 ∨ k = 8 ∨ k = 12
  · rcases hb with rfl | rfl | rfl <;> simp only [ann] at hA
    · obtain ⟨hm, h2, rfl⟩ := hA
      rcases barSync_step (by simp [hcode, hpc, body]) hm hv with ⟨i, u0, w0, u, w, -, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc]⟩
        simp only [ann, TState.adv, hpc, hm, h2, true_and]
        exact ⟨i, u0, w0, u, w, rfl⟩
      · refine ⟨⟨by simp [hcode, body], ?_⟩, by simp [μ, hcode, body, hpc]⟩
        simp only [hcode, body, List.length_cons, List.length_nil, ann, hpc]
        exact .inr (.inl ⟨i, by simpa [Bad, hpc] using hi, rfl⟩)
    · obtain ⟨hm, h2, i, u0, w0, u, w, v, rfl⟩ := hA
      rcases barSync_step (by simp [hcode, hpc, body]) hm hv with ⟨j, u1, w1, u', w', -, rfl, rfl⟩ | ⟨j, hi, rfl, rfl⟩
      · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc]⟩
        simp only [ann, TState.adv, hpc, h2, true_and]
        exact ⟨i, u0, w0, u, w, v, j, u1, w1, u', w', rfl⟩
      · refine ⟨⟨by simp [hcode, body], ?_⟩, by simp [μ, hcode, body, hpc]⟩
        simp only [hcode, body, List.length_cons, List.length_nil, ann, hpc]
        exact .inr (.inr ⟨i, u0, w0, u, w, v, j, .inl ⟨by simpa [Bad, hpc] using hi, rfl⟩⟩)
    · obtain ⟨hm, i, u0, w0, u, w, v, n, hl, hn, rfl⟩ := hA
      rcases barSync_step (by simp [hcode, hpc, body]) hm hv with ⟨j, u1, w1, u', w', -, rfl, rfl⟩ | ⟨j, hi, rfl, rfl⟩
      · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc]⟩
        simp only [ann, TState.adv, hpc]
        exact ⟨i, u0, w0, u, w, v, n, j, u1, w1, u', w', hl, hn, rfl⟩
      · refine ⟨⟨by simp [hcode, body], ?_⟩, by simp [μ, hcode, body, hpc]⟩
        simp only [hcode, body, List.length_cons, List.length_nil, ann, hpc]
        exact .inr (.inr ⟨i, u0, w0, u, w, v, j, .inr ⟨⟨n, hl, hn⟩, by simpa [Bad, hpc] using hi, rfl⟩⟩)
  · interval_cases k
    all_goals try (simp [ann] at hA; done)
    all_goals try (simp at hb; done)
    all_goals kstep hcode hpc hv [A, ann, μ, TState.adv, TState.set, TState.num, TState.val, e, st, ld, ex, pre, mid, body, differ]
    all_goals omega

set_option maxHeartbeats 2000000 in
/-- **Progress**: an annotated state is exited or has a step. -/
theorem progress {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env (vals (.tid .x)) s rs) : ¬Prog.NoStep env s := by
  have hcode := hk.code_is hD
  rintro ⟨hx, no⟩
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases hb : k = 4 ∨ k = 8 ∨ k = 12
  · refine no _ _ (bar_valid (ins := fun _ => none) (hpc ▸ ?_) hpc rfl (by simp [Offers.all]) (by simp [ArgOk, Offers.all]) (.num 0) (.num 0) (.num 0) (.num 0))
    rcases hb with rfl | rfl | rfl <;> simp [hcode, body]
  suffices ∃ r z, Valid env s r z ∧ True from let ⟨r, z, h, _⟩ := this; no r z h
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals try (simp at hb; done)
  all_goals kprog hcode hpc (fun _ => True) [A, ann, Exited, body, pre, differ]
  all_goals first | exact ⟨⟨.all⟩, .all _, rfl⟩ | exact ⟨⟨.all⟩, ⟨.all⟩⟩

end Thread

/-! ## The launch -/

/-- One CTA of `B` threads. -/
abbrev launch (B : Nat) : KLaunch := KLaunch.line 1 B 0 [] []
abbrev Th (B : Nat) := Fin (launch B).nctas × Fin (launch B).nthreads

/-- The lines of a thread's barriers: line 4's, then line `w`'s. -/
def site (w : Nat) (m : Nat) : Nat := if m = 0 then 4 else w

/-- The thread loaded another number than 1. -/
def Strays (t : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∃ v n, rs[(pre t).length + 1]? = some (ld v) ∧ Loaded 4 v n ∧ n % 2 ^ 32 ≠ 1

/-- **What an access of bytes is**, by its record: thread 0's store of 1 before the first barrier, a load after it, or thread 0's
store of 2 after the second. -/
def DShape (t : Nat) (rs : List (StepOut Loc)) (i : Nat) (fp : List Loc) (a : Op Empty .thread) : Prop :=
  rs[i]? = some ⟨[[.acc ⟨fp, a⟩]], []⟩ ∧ fp = x4 ∧ ((t = 0 ∧ i = 3 ∧ rnd rs i = 0 ∧ a = .write .weak 1) ∨
    (rnd rs i = 1 ∧ i = (pre t).length + 1 ∧ ∃ v, a = .read .weak .ret v) ∨ (t = 0 ∧ rnd rs i = 2 ∧ a = .write .weak 2))

section Records
variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)}

/-- **Every run is in rounds**, its second barrier at line 8 unless it loaded another number than 1. -/
theorem phased (hc : c = 0) (hA : A (ℓ.env d c t) t s rs) :
    ∃ w, PhasedUpTo (ℓ.env d c t) c (site w) rs ∧ (w = 8 ∨ Strays t rs) := by
  subst hc
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  have hpre : ∀ w, Phased (ℓ.env d 0 t) 0 (site w) 0 (pre t) := fun w => by
    simpa using Finish.ph_data (env := ℓ.env d 0 t) (c := 0) (site := site w) (rs := []) (tl := pre t) .nil
      (by unfold pre; split <;> simp [StepOut.Data, Ev.Data, e, st, x4])
  have data : ∀ {v}, (ld v).Data 0 := by simp [StepOut.Data, Ev.Data, ld, x4]
  have h1 : ∀ w i u0 w0 u w' v, Phased (ℓ.env d 0 t) 0 (site w) 1 (pre t ++ mid (ℓ.env d 0 t) v i u0 w0 u w' ++ [e, e]) :=
    fun w i u0 w0 u w' v => Finish.ph_data (Finish.ph_bar (hpre w) (tl := [ld v]) (by simp [data])) (by simp [StepOut.Data, e])
  have stray : ∀ {i u0 w0 u w' v n tl}, Loaded 4 v n → n % 2 ^ 32 ≠ 1 →
      Strays t (pre t ++ mid (ℓ.env d 0 t) v i u0 w0 u w' ++ tl) := fun {_ _ _ _ _ v n _} hl hn =>
    ⟨v, n, by simp [mid], hl, hn⟩
  have ends : ∀ r ∈ [e] ++ (if t = 0 then [st 2] else []) ++ [ex], r.Data 0 := by
    split <;> simp [StepOut.Data, Ev.Data, e, st, ex, x4]
  interval_cases k <;> simp only [ann] at hA
  · exact ⟨8, .inl ⟨0, by rw [hA.2.1]; exact .nil⟩, .inl rfl⟩
  · exact ⟨8, .inl ⟨0, by rw [hA.2.1]; exact .of_data (by simp [StepOut.Data, e])⟩, .inl rfl⟩
  · exact ⟨8, .inl ⟨0, by rw [hA.2.1]; exact .of_data (by simp [StepOut.Data, e])⟩, .inl rfl⟩
  · exact ⟨8, .inl ⟨0, by rw [hA.2.2.1]; exact .of_data (by simp [StepOut.Data, e])⟩, .inl rfl⟩
  · obtain ⟨-, -, rfl⟩ := hA
    exact ⟨8, .inl ⟨0, hpre 8⟩, .inl rfl⟩
  · obtain ⟨-, -, i, u0, w0, u, w, rfl⟩ := hA
    exact ⟨8, .inl ⟨1, Finish.ph_bar (hpre 8) (tl := []) (by simp)⟩, .inl rfl⟩
  · obtain ⟨-, -, i, u0, w0, u, w, v, n, -, -, rfl⟩ := hA
    exact ⟨8, .inl ⟨1, Finish.ph_bar (hpre 8) (tl := [ld v]) (by simp [data])⟩, .inl rfl⟩
  · obtain ⟨-, -, i, u0, w0, u, w, v, n, -, -, rfl⟩ := hA
    exact ⟨8, .inl ⟨1, Finish.ph_data (Finish.ph_bar (hpre 8) (tl := [ld v]) (by simp [data])) (by simp [StepOut.Data, e])⟩, .inl rfl⟩
  · obtain ⟨-, -, i, u0, w0, u, w, v, rfl⟩ := hA
    exact ⟨8, .inl ⟨1, h1 ..⟩, .inl rfl⟩
  · obtain ⟨-, i, u0, w0, u, w, v, j, u1, w1, u', w', rfl⟩ := hA
    exact ⟨8, .inl ⟨2, Finish.ph_bar (h1 8 ..) (tl := []) (by simp)⟩, .inl rfl⟩
  · obtain ⟨-, i, u0, w0, u, w, v, j, u1, w1, u', w', rfl⟩ := hA
    exact ⟨8, .inl ⟨2, Finish.ph_bar (h1 8 ..) (tl := [e]) (by simp [StepOut.Data, e])⟩, .inl rfl⟩
  · obtain ⟨i, u0, w0, u, w, v, j, u1, w1, u', w', rfl⟩ := hA
    exact ⟨8, .inl ⟨2, Finish.ph_data (Finish.ph_bar (h1 8 ..) (tl := [e]) (by simp [StepOut.Data, e]))
      fun r hr => ends r (by simp [hr])⟩, .inl rfl⟩
  · obtain ⟨-, i, u0, w0, u, w, v, n, hl, hn, rfl⟩ := hA
    exact ⟨12, .inl ⟨1, h1 ..⟩, .inr (stray hl hn)⟩
  · obtain ⟨i, u0, w0, u, w, v, n, j, u1, w1, u', w', hl, hn, rfl⟩ := hA
    exact ⟨12, .inl ⟨2, Finish.ph_bar (h1 12 ..) (tl := []) (by simp)⟩, .inr (by rw [List.append_assoc]; exact stray hl hn)⟩
  · obtain ⟨i, u0, w0, u, w, v, j, u1, w1, u', w', rfl | ⟨⟨n, hl, hn⟩, rfl⟩⟩ | ⟨i, -, rfl⟩ |
      ⟨i, u0, w0, u, w, v, j, ⟨-, rfl⟩ | ⟨⟨n, hl, hn⟩, -, rfl⟩⟩ := hA
    · refine ⟨8, .inl ⟨2, ?_⟩, .inl rfl⟩
      have := Finish.ph_bar (h1 8 i u0 w0 u w v) (i := j) (u0 := u1) (w0 := w1) (u := u') (w := w')
        (tl := [e] ++ (if t = 0 then [st 2] else []) ++ [ex]) ends
      rw [show site 8 1 = 8 from rfl] at this
      simpa using this
    · exact ⟨12, .inl ⟨2, Finish.ph_bar (h1 12 ..) (tl := [ex]) (by simp [StepOut.Data, Ev.Data, ex])⟩,
        .inr (by rw [List.append_assoc]; exact stray hl hn)⟩
    · exact ⟨8, .inr ⟨0, _, i, hpre 8, rfl⟩, .inl rfl⟩
    · exact ⟨8, .inr ⟨1, _, j, h1 .., rfl⟩, .inl rfl⟩
    · exact ⟨12, .inr ⟨1, _, j, h1 .., rfl⟩, .inr (by rw [List.append_assoc]; exact stray hl hn)⟩

/-- A run with a record that says its line failed ends there, with the failed meeting, at the end of the code. -/
theorem failed (hA : A (ℓ.env d c t) t s rs) (bad : ∃ r ∈ rs, r.fails = true) : s.pc = 15 ∧
    ∃ r0 m c' j, rs = r0 ++ [badRec (ℓ.env d c t) m c' j] ∧ (∀ r ∈ r0, r.fails = false) ∧ Bad c' j ∧
      (m = 0 ∧ c' = 4 ∨ m = 1 ∧ (c' = 8 ∨ Strays t rs)) := by
  have ok {xs : List (StepOut Loc)} (h : ∀ r ∈ xs, r.fails = false) : ¬∃ r ∈ xs, r.fails = true := fun ⟨r, m, f⟩ => by
    cases (h r m).symm.trans f
  have fe : e.fails = false := rfl
  have fs n : (st n).fails = false := rfl
  have fl v : (ld v).fails = false := rfl
  have fx : ex.fails = false := rfl
  have fb m c' i u0 w0 u w : (barRec (ℓ.env d c t) m c' i u0 w0 u w).fails = false := rfl
  have quiet : ∀ r ∈ pre t, r.fails = false := by unfold pre; split <;> simp [fe, fs]
  have more {tl : List (StepOut Loc)} (h : ∀ r ∈ tl, r.fails = false) : ∀ r ∈ pre t ++ tl, r.fails = false :=
    List.forall_mem_append.2 ⟨quiet, h⟩
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases h15 : k = 15
  · subst h15
    refine ⟨hpc, ?_⟩
    simp only [ann] at hA
    obtain ⟨i, u0, w0, u, w, v, j, u1, w1, u', w', rfl | ⟨-, rfl⟩⟩ | ⟨i, hi, rfl⟩ |
      ⟨i, u0, w0, u, w, v, j, ⟨hj, rfl⟩ | ⟨⟨n, hl, hn⟩, hj, rfl⟩⟩ := hA
    · exact (ok (by simp only [List.append_assoc]; exact more (by split <;> simp [mid, fe, fs, fl, fx, fb])) bad).elim
    · exact (ok (by simp only [List.append_assoc]; exact more (by simp [mid, fe, fl, fx, fb])) bad).elim
    · exact ⟨_, 0, 4, i, rfl, quiet, hi, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, 1, 8, j, rfl, by simp only [List.append_assoc]; exact more (by simp [mid, fe, fl, fb]), hj, .inr ⟨rfl, .inl rfl⟩⟩
    · exact ⟨_, 1, 12, j, rfl, by simp only [List.append_assoc]; exact more (by simp [mid, fe, fl, fb]), hj,
        .inr ⟨rfl, .inr ⟨v, n, by simp [mid], hl, hn⟩⟩⟩
  · refine (ok ?_ bad).elim
    interval_cases k <;> simp only [ann] at hA
    all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
    all_goals subst_vars
    all_goals first
      | exact (h15 rfl).elim
      | exact quiet
      | (simp [fe]; done)
      | ((try simp only [List.append_assoc]); refine more ?_; (try split) <;> simp [mid, fe, fs, fl, fb])

set_option maxHeartbeats 2000000 in
/-- What an event of a run is: an access of bytes, the exit, a failure, or a barrier's event at a word. -/
theorem dshape (hA : A (ℓ.env d c t) t s rs) {i k j : Nat} {x : Ev Loc} (hp : (i, k, j, x) ∈ positions rs) :
    (∃ fp a, k = 0 ∧ x = .acc ⟨fp, a⟩ ∧ DShape t rs i fp a) ∨ x = .exit ∨ x = .fail ∨
      ∃ l, (∀ p, ¬l.ByteAt p) ∧ ((∃ a, x = .acc ⟨[l], a⟩ ∧ a.obj = true) ∨ ∃ o ins, x = .meet l o ins) := by
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k', hpc⟩ : ∃ k', s.pc = k' := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases h0 : t = 0
  all_goals interval_cases k' <;> simp only [ann] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals simp_all [positions, posFrom, pre, mid, e, st, barRec, badRec, ld, ex, Finish.env_meet, Finish.env_bar]
  all_goals (casesm* _ ∨ _, _ ∧ _) <;> subst_vars <;>
    simp_all [DShape, rnd, StepOut.isBar, List.filter_cons, Op.obj, Upd.obj, Cond.obj, pre]

/-- Thread 0 past its first barrier has made its store. -/
theorem stored {env : Env Reg Loc} (hA : A env 0 s rs) (h : 0 < rnd rs rs.length) : rs[3]? = some (st 1) := by
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k <;> simp only [ann] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals simp_all [pre, rnd, e, st, badRec, StepOut.isBar]

end Records

section Launch
variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B : Nat} (hB : B ≤ 1024)
include hd hB

omit hB in
theorem bytes_x (t : Nat) : ((launch B).env d 0 t).bytes (.sp .shared) 4 4 (((launch B).env d 0 t).window + 1024) = some x4 := by
  have hs := decoded_x
  rw [hd] at hs
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
  have ht : ∀ (K : Clusters) al n, d.V.locateIn K 0 t (.sp .shared) al n = d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) al n := fun K al n => by
    simp only [Vars.locateIn, Clusters.rank_zero, Vars.locate_shared_tid d.V 0 t 0]
  simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, KDecoded.vars_none hs.1, Clusters.rank_zero, Nat.zero_mul,
    Nat.zero_add, ht, hs.2.1, hs.2.2, guard, ite_true, pure_bind]

/-- Every thread's annotation and progress, at its `%tid.x`. -/
theorem thread (th : Th B) : Annot ((launch B).env d th.1 th.2) (A ((launch B).env d th.1 th.2) th.2) μ ∧
    ∀ s rs, A ((launch B).env d th.1 th.2) th.2 s rs → ¬Prog.NoStep ((launch B).env d th.1 th.2) s := by
  refine KLaunch.line_th (Q := fun env _ t => env.bytes (.sp .shared) 4 4 (env.window + 1024) = some x4 →
    Annot env (A env t) μ ∧ ∀ s rs, A env t s rs → ¬Prog.NoStep env s)
    (fun _ _ hk _ ht hs => ⟨annot hk (KDecoded.is_of decoded hd) hs ht, fun _ _ => progress hk (KDecoded.is_of decoded hd) hs⟩)
    (by norm_num) hB th ?_
  rw [KLaunch.line_cta th.1]; exact bytes_x hd _

variable {runs : Th B → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch B).prog d).env th) (((launch B).prog d).env th).start (runs th) s)
  {E : Type} {X : Exec (ids (Th B) Nat Nat Loc) E} (hx : ((launch B).prog d).Executes runs X) (hadm : X.Admitted)
include hrun hx hadm

/-- **Every thread loads 1**: thread 0's first store causes the load, and its second, a barrier later, is caused by it. -/
theorem loads_one {t : Th B} {v : Val} (hv : (runs t)[(pre t.2).length + 1]? = some (ld v)) : v = .num 1 := by
  have hA : ∀ th, ∃ s, A ((launch B).env d th.1 th.2) th.2 s (runs th) := fun th =>
    let ⟨s, g⟩ := hrun th; ⟨s, ((thread hd hB th).1.run g).1⟩
  choose w hph hw using fun th => let ⟨_, h⟩ := hA th; phased (KLaunch.line_cta th.1) h
  have hx' := hx
  obtain ⟨name, -, -, hn, hro, hcta, -⟩ := hx'
  have hct : ∀ th : Th B, X.cta th = th.1 := fun th => by rw [hcta]; rfl
  have shape : ∀ e, X.IsInit e ∨ ∃ t i k x, X.ev e = .own t (t, i) k x ∧
      ((∃ fp a, k = 0 ∧ x = .acc ⟨fp, a⟩ ∧ DShape t.2 (runs t) i fp a) ∨ x = .exit ∨ x = .fail ∨
        ∃ l, (∀ p, ¬l.ByteAt p) ∧ ((∃ a, x = .acc ⟨[l], a⟩ ∧ a.obj = true) ∨ ∃ o ins, x = .meet l o ins)) := by
    intro e
    rcases Prog.event_cases hn (fun t i r hr => (hph t).unit (fun _ _ _ _ _ _ => rfl) hr) e with
      ⟨l, -, h⟩ | ⟨t, i, k, j, x, hp, -, h⟩
    · exact .inl ⟨_, _, h⟩
    · obtain ⟨s, hA⟩ := hA t
      exact .inr ⟨t, i, k, x, h, dshape hA hp⟩
  have byte : ∀ {e t i k x}, X.ev e = .own t (t, i) k x → (∃ l ∈ x.fp, ∃ p, l.ByteAt p) →
      ∃ a, k = 0 ∧ x = .acc ⟨x4, a⟩ ∧ DShape t.2 (runs t) i x4 a := by
    rintro e t i k x he ⟨l, hl, hb⟩
    rcases shape e with hi | ⟨t', i', k', x', h, hs⟩
    · exact absurd hi (not_init_own he)
    obtain ⟨rfl, h1, rfl, rfl⟩ := Event.own.inj (he.symm.trans h)
    cases h1
    rcases hs with ⟨fp, a, rfl, rfl, hs⟩ | rfl | rfl | ⟨l', hl', ⟨a, rfl, -⟩ | ⟨o, ins, rfl⟩⟩
    · obtain rfl := hs.2.1; exact ⟨a, rfl, rfl, hs⟩
    · simp [Ev.fp] at hl
    · simp [Ev.fp] at hl
    all_goals obtain ⟨p, hp⟩ := hb; simp only [Ev.fp, List.mem_singleton] at hl; subst hl; exact (hl' p hp).elim
  have first : Loc.byte "x" (some (0, none)) 0 ∈ x4 := by simp [x4]
  have at_ : ∀ {a}, ∃ l ∈ (Ev.acc ⟨x4, a⟩ : Ev Loc).fp, ∃ p, l.ByteAt p := fun {_} => ⟨_, first, _, rfl⟩
  have off : ∀ {e t r k a}, X.ev e = .own t r k (.acc ⟨x4, a⟩) → X.OffWords (fun c => .bar c 0) e := fun h _ hl => by
    simp [Exec.In, Exec.fp, h, Ev.fp, x4] at hl
  obtain ⟨y, hy⟩ := hx.own_event (t := t) (i := (pre t.2).length + 1) (k := 0) (j := 0) (x := .acc ⟨x4, .read .weak .ret v⟩)
    (by simp [ownAt, hv, ld])
  obtain ⟨_, -, hya, -, -, ⟨-, h3, -⟩ | ⟨h1, -⟩ | ⟨-, -, h⟩⟩ := byte hy at_
  · have : 3 ≤ (pre t.2).length := by unfold pre; split <;> simp
    omega
  swap; · cases hya; cases h
  have hmy : X.IsMemOp y := by simp [Exec.IsMemOp, Exec.Reads, Exec.acc?, hy, Op.reads]
  let t0 : Th B := (t.1, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.2.isLt⟩)
  have made := Finish.made hx hph hadm hy (by simp [Ev.Data, x4, KLaunch.line_cta t.1]) hmy (m := 0) (by omega) t0 rfl
  obtain ⟨s0, hA0⟩ := hA t0
  obtain ⟨z, hz⟩ := hx.own_event (t := t0) (i := 3) (k := 0) (j := 0) (x := .acc ⟨x4, .write .weak 1⟩)
    (by simp [ownAt, stored hA0 made, st])
  have hmz : X.IsMemOp z := by simp [Exec.IsMemOp, Exec.Writes, Exec.acc?, hz, Op.writes]
  have R := rounds hx hph
  have cause : ∀ {a b t t' i i' x y}, X.ev a = .own t (t, i) 0 (.acc ⟨x4, x⟩) → X.ev b = .own t' (t', i') 0 (.acc ⟨x4, y⟩) →
      X.IsMemOp a → X.IsMemOp b → rnd (runs t) i < rnd (runs t') i' → X.proxy a = .generic → X.proxy b = .generic →
      X.Cause a b := fun {_ _ t t' _ _ _ _} ha hb ma mb lt pa pb =>
    R.cause hadm ha hb ma mb (off ha) (off hb) (by rw [hct, hct, KLaunch.line_cta t.1, KLaunch.line_cta t'.1])
      (by simpa [round, ha, hb] using lt) pa pb
  obtain ⟨_, -, hza, -, -, ⟨-, -, h0, -⟩ | ⟨-, -, _, h⟩ | ⟨-, -, h⟩⟩ := byte hz at_
  rotate_left; · cases hza; cases h
  · cases hza; cases h
  have eq : X.rv y = X.wv z := by
    refine LemLast.rv_last hadm (by simp [Exec.Reads, Exec.acc?, hy, Op.reads]) (not_init_own hy)
      (by simp [Exec.Writes, Exec.acc?, hz, Op.writes]) (by simp [Exec.fp, hz, hy, Ev.fp]) (not_init_own hz)
      (fun e => by subst e; rw [hz] at hy; simp at hy) (cause hz hy hmz hmy (by omega) (proxy_own hz) (proxy_own hy)) ?_
      (.inr ⟨1, 8, by simp [Exec.wv, hz, Exec.acc?], fun l hl => by
        obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx
        simp only [Exec.fp, hy, Ev.fp, x4, List.mem_map] at hl
        obtain ⟨_, _, rfl⟩ := hl
        rw [hsp]; rfl, by simp [Exec.fp, hy, Ev.fp, x4]⟩)
    rintro b hb ⟨l, hl', hl⟩ hi hne -
    have hl : l ∈ x4 := by simpa [Exec.In, Exec.fp, hy, Ev.fp] using hl
    have hb' : ∃ p, l.ByteAt p := by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl; exact ⟨_, rfl⟩
    rcases shape b with h | ⟨t', i, k, x, h, -⟩
    · exact absurd h hi
    obtain ⟨a, rfl, rfl, -, -, hs⟩ := byte h ⟨l, by simpa [Exec.In, Exec.fp, h] using hl', hb'⟩
    have mb : X.IsMemOp b := .inr hb
    rcases hs with ⟨h0', rfl, -, rfl⟩ | ⟨-, -, _, rfl⟩ | ⟨-, h2, rfl⟩
    · obtain rfl : t' = t0 := KLaunch.line_th_eq h0'
      exact absurd (Finish.same hx hph h hz mb hmz) hne
    · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hb
    · exact .inr (cause hy h hmy mb (by omega) (proxy_own hy) (proxy_own h))
  simpa [Exec.rv, Exec.wv, hy, hz, Exec.acc?, Op.mapR, Op.rv?] using eq

end Launch

/-- What a thread issues is a run where no record says that its line failed. -/
theorem _root_.Lachesis.Issues.run {R L : Type} [DecidableEq R] {env : Env R L} : ∀ {rs : List (StepOut L)} {s u : TState R},
    Issues env s rs u → (∀ r ∈ rs, r.fails = false) → Run env s rs u
  | [], _, _, h, _ => h
  | _ :: _, _, _, ⟨v, h, k⟩, q => ⟨v, h.resolve_right fun f => (by cases (q _ (.head _)).symm.trans f.fail),
      Issues.run k fun r m => q r (.tail _ m)⟩

/-- **A failure ends its thread's records**: a line that fails is a barrier whose meeting failed, which holds what follows. -/
theorem ends {d : KDecoded} (hd : decodeKernelText text = .ok d) {B : Nat} (hB : B ≤ 1024) (th : Th B) {pre tail : List (StepOut Loc)}
    {s z : TState Reg} (run : Run ((launch B).env d th.1 th.2) ((launch B).env d th.1 th.2).start pre s)
    (bad : ∃ r ∈ pre, r.fails = true) (whole : Issues ((launch B).env d th.1 th.2) ((launch B).env d th.1 th.2).start (pre ++ tail) z) :
    tail = [] := by
  obtain ⟨annot, progress⟩ := thread hd hB th
  have len : ((launch B).env d th.1 th.2).code.length = 15 := by
    rw [show ((launch B).env d th.1 th.2).code = body from (KDecoded.is_of decoded hd).body]; rfl
  obtain ⟨-, r0, m, c, j, rfl, quiet, -⟩ := failed (annot.run run).1 bad
  rw [List.append_assoc] at whole
  obtain ⟨v, h, w, hw, h'⟩ := RunBy.split whole
  have hA := (annot.run (Issues.run h quiet)).1
  have out {b} (hv : Valid _ v (badRec ((launch B).env d th.1 th.2) m c j) b) : b.pc = 15 :=
    (failed (annot.step hA hv).1 ⟨badRec ((launch B).env d th.1 th.2) m c j, by simp, rfl⟩).1
  have pc : w.pc = 15 := by
    generalize badRec ((launch B).env d th.1 th.2) m c j = q at hw out
    rcases hw with hv | hf
    · exact out hv
    · exact (progress _ _ hA hf.noStep).elim
  cases tail with
  | nil => rfl
  | cons r tail =>
    have none : ((launch B).env d th.1 th.2).code[w.pc]? = none := List.getElem?_eq_none (by rw [len, pc])
    obtain ⟨_, hv | hf, -⟩ := h'
    · simp [Valid, none] at hv
    · exact (hf.noStep.1 none).elim

/-- **No thread of the flag kernel fails**, for one CTA of up to 1,024 threads, whatever threads issue past failures: a failure
is a barrier's, past which nothing is issued, so the runs alone reach it; there every thread loads 1 and goes to the
one line. -/
theorem flag_clean {d : KDecoded} (hd : decodeKernelText text = .ok d) {B : Nat} (hB : B ≤ 1024) :
    ¬((launch B).prog d).Undefined := by
  intro bad
  have never th {s rs} (run : Run (((launch B).prog d).env th) (((launch B).prog d).env th).start rs s) :=
    (thread hd hB th).2 s _ ((thread hd hB th).1.run run).1
  obtain ⟨runs, ⟨hrun, hm, -⟩, E, X, hx, hadm, bad | ⟨t, s, g, no, -⟩⟩ := bad.ordinary_of_silent fun hi _ _ th _ _ tail run eq past r hr => by
    obtain ⟨_, hz⟩ := hi.1 th
    obtain rfl : tail = [] := ends hd hB th run (past.resolve_left fun h => never th run h.1) (eq ▸ hz)
    cases hr
  swap; · exact never t g no
  have straight : ∀ th : Th B, ¬Strays th.2 (runs th) := fun th ⟨v, n, hv, hl, hn⟩ => by
    obtain rfl := loads_one hd hB hrun hx hadm hv
    simp [Loaded] at hl
    omega
  obtain ⟨t, r, mem, st, hst, hf⟩ := hx.failed_iff.1 bad
  obtain ⟨s, g⟩ := hrun t
  obtain ⟨-, r0, m, c, j, hr, -, bad, hm'⟩ := failed ((thread hd hB t).1.run g).1 ⟨r, mem, StepOut.fails_iff.2 ⟨st, hst, hf⟩⟩
  have line : c = site 8 m := by
    rcases hm' with ⟨rfl, h⟩ | ⟨rfl, h | h⟩
    exacts [h, h, (straight t h).elim]
  have good : (j.all (·.site == c) && j.all (·.arg == 0)) = true := by
    rw [line]
    refine Lachesis.sites (site := site 8) (rs := runs) (runs := runs) hm (fun th => ?_) (fun _ => List.prefix_rfl)
      (th := t) (i := r0.length) (k := 0) (j := 0) (l := ((launch B).env d t.1 t.2).meet full m) (o := ⟨site 8 m, 0⟩) ?_ fun u i' k' j' o' y h => ?_
    · obtain ⟨s, g⟩ := hrun th
      obtain ⟨w, h, rfl | h'⟩ := phased (KLaunch.line_cta th.1) ((thread hd hB th).1.run g).1
      exacts [h, (straight th h').elim]
    · rw [ownAt, hr]; simp [badRec, line]
    · obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.mp h
      exact (List.getElem?_eq_some_iff.mp hr).1
  rw [Bad] at bad
  rw [bad] at good
  cases good

#print axioms arrive_undefined
#print axioms count_undefined
#print axioms flag_clean

end Lachesis.BarrierCycles
