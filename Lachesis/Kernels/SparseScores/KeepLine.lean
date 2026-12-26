import Kernels.SparseScores.KeepStep

/-! # The lines that give a register its number

Written by `scripts/keep.py`. -/

namespace Lachesis.SparseScores.Pf
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s : State} {g : Nat → Nat}

set_option maxRecDepth 100000 in
theorem l11 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 11) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 0) hp (by decide +kernel) rfl
  refine one h hp (o := .mov) (x := 14) (as := [.reg 0]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [14]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact rfl) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l798 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 798) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 3) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 32)) (x := 622) (as := [.reg 3, .imm 1]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [622]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_add ..).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l799 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 799) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 622) hp (by decide +kernel) rfl
  refine one h hp (o := (.shr 32 false)) (x := 623) (as := [.reg 622, .imm 1]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [623]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_shr_div (P := 2) (by decide)).trans (by unfold pairs; omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l800 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 800) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 14) hp (by decide +kernel) rfl; have h1 := hk.val (r := 623) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 624) (as := [.reg 14, .reg 623]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [624]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l827 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 827) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r0 : g 0 < pairs k := hr 0 rfl
  have h0 := hk.val (r := 14) hp (by decide +kernel) rfl
  refine one h hp (o := .mov) (x := 650) (as := [.reg 14]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 1) (u := g 0) (xs := [650]) (ex := [1]) hp (congrArg (· + 1) hp) (by decide +kernel) (hb 0) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact rfl) (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; all_goals (simp only [prop, upd, ↓reduceIte, Nat.reduceEqDiff]; first | exact hr _ rfl | omega))⟩

set_option maxRecDepth 100000 in
theorem l828 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 828) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 650) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 32)) (x := 14) (as := [.reg 650, .imm 148]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 0) (u := (g 1 + 148) % 4294967296) (xs := [14]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (Nat.mod_lt _ (by decide)) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact rfl) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l829 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 829) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r1 : g 1 < pairs k := hr 1 rfl
  have h0 := hk.val (r := 650) hp (by decide +kernel) rfl
  refine one h hp (o := (.shl 32)) (x := 651) (as := [.reg 650, .imm 1]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [651]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_shl (P := 2) (by decide)).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l834 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 834) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  obtain ⟨a0, h0⟩ := hk.any (r := 655) hp (by decide +kernel); obtain ⟨a1, h1⟩ := hk.any (r := 4) hp (by decide +kernel)
  refine one h hp (o := (.min 32 false)) (x := 656) (as := [.reg 655, .reg 4]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 2) (u := (AluOp.apply (.min 32 false) [a0, a1])) (xs := [656]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (min_lt _ _) (set_off _ _) (set_on fun w hw => by cases hw; rfl) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l837 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 837) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  obtain ⟨a0, h0⟩ := hk.any (r := 658) hp (by decide +kernel); obtain ⟨a1, h1⟩ := hk.any (r := 4) hp (by decide +kernel)
  refine one h hp (o := (.min 32 false)) (x := 659) (as := [.reg 658, .reg 4]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 3) (u := (AluOp.apply (.min 32 false) [a0, a1])) (xs := [659]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (min_lt _ _) (set_off _ _) (set_on fun w hw => by cases hw; rfl) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l838 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 838) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r1 : g 1 < pairs k := hr 1 rfl
  have h0 := hk.val (r := 651) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 32)) (x := 660) (as := [.reg 651, .imm 1]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [660]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact or_one (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l843 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 843) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  obtain ⟨a0, h0⟩ := hk.any (r := 664) hp (by decide +kernel); obtain ⟨a1, h1⟩ := hk.any (r := 4) hp (by decide +kernel)
  refine one h hp (o := (.min 32 false)) (x := 665) (as := [.reg 664, .reg 4]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 4) (u := (AluOp.apply (.min 32 false) [a0, a1])) (xs := [665]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (min_lt _ _) (set_off _ _) (set_on fun w hw => by cases hw; rfl) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l846 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 846) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  obtain ⟨a0, h0⟩ := hk.any (r := 667) hp (by decide +kernel); obtain ⟨a1, h1⟩ := hk.any (r := 4) hp (by decide +kernel)
  refine one h hp (o := (.min 32 false)) (x := 668) (as := [.reg 667, .reg 4]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 5) (u := (AluOp.apply (.min 32 false) [a0, a1])) (xs := [668]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (min_lt _ _) (set_off _ _) (set_on fun w hw => by cases hw; rfl) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1053 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1053) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 656) hp (by decide +kernel) rfl
  refine one h hp (o := (.cvt 64 32 false)) (x := 874) (as := [.reg 656]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [874]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_cvt ..).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1054 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1054) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r1 : g 1 < pairs k := hr 1 rfl
  have h0 := hk.val (r := 651) hp (by decide +kernel) rfl; have h1 := hk.val (r := 5) hp (by decide +kernel) rfl
  refine one h hp (o := (.mulWide 32 false)) (x := 875) (as := [.reg 651, .reg 5]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [875]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_wide (by omega) (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1055 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1055) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r1 : g 1 < pairs k := hr 1 rfl
  have h0 := hk.val (r := 875) hp (by decide +kernel) rfl; have h1 := hk.val (r := 874) hp (by decide +kernel) rfl
  refine one h hp (o := (.sub 64)) (x := 876) (as := [.reg 875, .reg 874]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [876]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_subm (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1056 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1056) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 876) hp (by decide +kernel) rfl
  refine one h hp (o := (.shl 64)) (x := 877) (as := [.reg 876, .imm 1]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [877]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_shl (P := 2) (by decide)).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1057 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1057) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 8) hp (by decide +kernel) rfl; have h1 := hk.val (r := 877) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 64)) (x := 878) (as := [.reg 8, .reg 877]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [878]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1058 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1058) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 665) hp (by decide +kernel) rfl
  refine one h hp (o := (.cvt 64 32 false)) (x := 879) (as := [.reg 665]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [879]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_cvt ..).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1059 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1059) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r1 : g 1 < pairs k := hr 1 rfl
  have h0 := hk.val (r := 660) hp (by decide +kernel) rfl; have h1 := hk.val (r := 5) hp (by decide +kernel) rfl
  refine one h hp (o := (.mulWide 32 false)) (x := 880) (as := [.reg 660, .reg 5]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [880]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_wide (by omega) (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1060 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1060) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 880) hp (by decide +kernel) rfl; have h1 := hk.val (r := 879) hp (by decide +kernel) rfl
  refine one h hp (o := (.sub 64)) (x := 881) (as := [.reg 880, .reg 879]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [881]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_subm (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1061 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1061) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 881) hp (by decide +kernel) rfl
  refine one h hp (o := (.shl 64)) (x := 882) (as := [.reg 881, .imm 1]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [882]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_shl (P := 2) (by decide)).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1062 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1062) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 8) hp (by decide +kernel) rfl; have h1 := hk.val (r := 882) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 64)) (x := 883) (as := [.reg 8, .reg 882]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [883]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1063 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1063) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  obtain ⟨a0, h0⟩ := hk.any (r := 632) hp (by decide +kernel); obtain ⟨a1, h1⟩ := hk.any (r := 671) hp (by decide +kernel)
  refine one h hp (o := (.add 32)) (x := 884) (as := [.reg 632, .reg 671]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 6) (u := (AluOp.apply (.add 32) [a0, a1])) (xs := [884]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (add_lt _ _) (set_off _ _) (set_on fun w hw => by cases hw; rfl) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1068 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1068) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 884) hp (by decide +kernel) rfl; have h1 := hk.val (r := 665) hp (by decide +kernel) rfl
  refine one h hp (o := (.sub 32)) (x := 888) (as := [.reg 884, .reg 665]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 8) (u := (g 6 + (4294967296 - g 4)) % 4294967296) (xs := [888]) (ex := [2]) hp (congrArg (· + 1) hp) (by decide +kernel) (Nat.mod_lt _ (by decide)) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_subm (by omega)) (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; all_goals (simp only [prop, upd, ↓reduceIte, Nat.reduceEqDiff]; first | exact hr _ rfl | omega))⟩

set_option maxRecDepth 100000 in
theorem l1069 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1069) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 884) hp (by decide +kernel) rfl; have h1 := hk.val (r := 656) hp (by decide +kernel) rfl
  refine one h hp (o := (.sub 32)) (x := 889) (as := [.reg 884, .reg 656]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 9) (u := (g 6 + (4294967296 - g 2)) % 4294967296) (xs := [889]) (ex := [3]) hp (congrArg (· + 1) hp) (by decide +kernel) (Nat.mod_lt _ (by decide)) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_subm (by omega)) (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; all_goals (simp only [prop, upd, ↓reduceIte, Nat.reduceEqDiff]; first | exact hr _ rfl | omega))⟩

set_option maxRecDepth 100000 in
theorem l1075 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1075) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r2 : (g 8 + g 4) % 4294967296 = g 6 := hr 2 rfl; have r3 : (g 9 + g 2) % 4294967296 = g 6 := hr 3 rfl
  have h0 := hk.val (r := 884) hp (by decide +kernel) rfl
  refine one h hp (o := .mov) (x := 894) (as := [.reg 884]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 7) (u := g 6) (xs := [894]) (ex := [4, 5]) hp (congrArg (· + 1) hp) (by decide +kernel) (hb 6) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact rfl) (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; all_goals (simp only [prop, upd, ↓reduceIte, Nat.reduceEqDiff]; first | exact hr _ rfl | omega))⟩

set_option maxRecDepth 100000 in
theorem l1076 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1076) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 894) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 32)) (x := 895) (as := [.reg 894, .imm 384]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [895]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1192 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1192) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 889) hp (by decide +kernel) rfl; have h1 := hk.val (r := 5) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1068) (as := [.reg 889, .reg 5]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1068]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1193 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1193) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 656) hp (by decide +kernel) rfl; have h1 := hk.val (r := 894) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .gt 32 false)) (x := 1069) (as := [.reg 656, .reg 894]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1069]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_gtu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1194 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1194) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 894) hp (by decide +kernel) rfl; have h1 := hk.val (r := 659) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1070) (as := [.reg 894, .reg 659]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1070]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1195 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1195) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1068) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1070) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1071) (as := [.reg 1068, .reg 1070]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1071]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1196 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1196) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1071) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1069) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1072) (as := [.reg 1071, .reg 1069]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1072]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1198 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1198) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 894) hp (by decide +kernel) rfl
  refine one h hp (o := (.mulWide 32 false)) (x := 1073) (as := [.reg 894, .imm 2]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1073]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_wide (by omega) (by decide)).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1199 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1199) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 878) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1073) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 64)) (x := 1074) (as := [.reg 878, .reg 1073]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1074]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1313 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1313) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 888) hp (by decide +kernel) rfl; have h1 := hk.val (r := 5) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1244) (as := [.reg 888, .reg 5]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1244]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1314 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1314) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 665) hp (by decide +kernel) rfl; have h1 := hk.val (r := 894) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .gt 32 false)) (x := 1245) (as := [.reg 665, .reg 894]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1245]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_gtu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1315 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1315) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 894) hp (by decide +kernel) rfl; have h1 := hk.val (r := 668) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1246) (as := [.reg 894, .reg 668]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1246]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1316 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1316) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1244) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1246) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1247) (as := [.reg 1244, .reg 1246]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1247]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1317 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1317) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1247) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1245) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1248) (as := [.reg 1247, .reg 1245]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1248]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1319 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1319) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 894) hp (by decide +kernel) rfl
  refine one h hp (o := (.mulWide 32 false)) (x := 1249) (as := [.reg 894, .imm 2]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1249]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_wide (by omega) (by decide)).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1320 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1320) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 883) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1249) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 64)) (x := 1250) (as := [.reg 883, .reg 1249]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1250]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1435 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1435) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 889) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 32)) (x := 1421) (as := [.reg 889, .imm 384]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1421]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1436 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1436) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1421) hp (by decide +kernel) rfl; have h1 := hk.val (r := 5) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1422) (as := [.reg 1421, .reg 5]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1422]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1437 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1437) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 656) hp (by decide +kernel) rfl; have h1 := hk.val (r := 895) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .gt 32 false)) (x := 1423) (as := [.reg 656, .reg 895]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1423]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_gtu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1438 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1438) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 895) hp (by decide +kernel) rfl; have h1 := hk.val (r := 659) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1424) (as := [.reg 895, .reg 659]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1424]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1439 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1439) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1422) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1424) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1425) (as := [.reg 1422, .reg 1424]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1425]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1440 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1440) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1425) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1423) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1426) (as := [.reg 1425, .reg 1423]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1426]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1442 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1442) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 895) hp (by decide +kernel) rfl
  refine one h hp (o := (.mulWide 32 false)) (x := 1427) (as := [.reg 895, .imm 2]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1427]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_wide (by omega) (by decide)).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1443 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1443) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 878) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1427) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 64)) (x := 1428) (as := [.reg 878, .reg 1427]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1428]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1557 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1557) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 888) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 32)) (x := 1598) (as := [.reg 888, .imm 384]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1598]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1558 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1558) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1598) hp (by decide +kernel) rfl; have h1 := hk.val (r := 5) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1599) (as := [.reg 1598, .reg 5]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1599]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1559 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1559) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 665) hp (by decide +kernel) rfl; have h1 := hk.val (r := 895) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .gt 32 false)) (x := 1600) (as := [.reg 665, .reg 895]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1600]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_gtu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1560 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1560) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 895) hp (by decide +kernel) rfl; have h1 := hk.val (r := 668) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1601) (as := [.reg 895, .reg 668]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1601]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1561 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1561) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1599) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1601) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1602) (as := [.reg 1599, .reg 1601]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1602]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1562 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1562) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1602) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1600) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1603) (as := [.reg 1602, .reg 1600]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1603]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1564 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1564) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 895) hp (by decide +kernel) rfl
  refine one h hp (o := (.mulWide 32 false)) (x := 1604) (as := [.reg 895, .imm 2]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1604]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_wide (by omega) (by decide)).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1565 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1565) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 883) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1604) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 64)) (x := 1605) (as := [.reg 883, .reg 1604]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1605]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1568 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1568) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r4 : (g 8 + g 4) % 4294967296 = g 7 := hr 4 rfl; have r5 : (g 9 + g 2) % 4294967296 = g 7 := hr 5 rfl
  have h0 := hk.val (r := 894) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 32)) (x := 894) (as := [.reg 894, .imm 768]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 7) (u := (g 7 + 768) % 4294967296) (xs := [894]) (ex := [6, 7]) hp (congrArg (· + 1) hp) (by decide +kernel) (Nat.mod_lt _ (by decide)) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; all_goals (simp only [prop, upd, ↓reduceIte, Nat.reduceEqDiff]; first | exact hr _ rfl | omega))⟩

set_option maxRecDepth 100000 in
theorem l1569 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1569) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r6 : (g 8 + g 4 + 768) % 4294967296 = g 7 := hr 6 rfl
  have h0 := hk.val (r := 888) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 32)) (x := 888) (as := [.reg 888, .imm 768]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 8) (u := (g 8 + 768) % 4294967296) (xs := [888]) (ex := [4]) hp (congrArg (· + 1) hp) (by decide +kernel) (Nat.mod_lt _ (by decide)) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; all_goals (simp only [prop, upd, ↓reduceIte, Nat.reduceEqDiff]; first | exact hr _ rfl | omega))⟩

set_option maxRecDepth 100000 in
theorem l1570 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1570) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; have r7 : (g 9 + g 2 + 768) % 4294967296 = g 7 := hr 7 rfl
  have h0 := hk.val (r := 889) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 32)) (x := 889) (as := [.reg 889, .imm 768]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 9) (u := (g 9 + 768) % 4294967296) (xs := [889]) (ex := [5]) hp (congrArg (· + 1) hp) (by decide +kernel) (Nat.mod_lt _ (by decide)) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; all_goals (simp only [prop, upd, ↓reduceIte, Nat.reduceEqDiff]; first | exact hr _ rfl | omega))⟩

set_option maxRecDepth 100000 in
theorem l1578 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1578) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  obtain ⟨a0, h0⟩ := hk.any (r := 886) hp (by decide +kernel); have h2 := hk.val (r := 884) hp (by decide +kernel) rfl
  refine one h hp (o := (.madLo 32)) (x := 1610) (as := [.reg 886, .imm 384, .reg 884]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h2]; rfl) rfl rfl ⟨_, hk.move (f := 10) (u := (AluOp.apply (.madLo 32) [a0, 384, _])) (xs := [1610]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (mad_lt _ _ _) (set_off _ _) (set_on fun w hw => by cases hw; rfl) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1694 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1694) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1610) hp (by decide +kernel) rfl; have h1 := hk.val (r := 656) hp (by decide +kernel) rfl
  refine one h hp (o := (.sub 32)) (x := 1783) (as := [.reg 1610, .reg 656]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1783]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_subm (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1695 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1695) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1783) hp (by decide +kernel) rfl; have h1 := hk.val (r := 5) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1784) (as := [.reg 1783, .reg 5]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1784]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1696 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1696) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1610) hp (by decide +kernel) rfl; have h1 := hk.val (r := 656) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .lt 32 false)) (x := 1785) (as := [.reg 1610, .reg 656]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1785]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_ltu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1697 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1697) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1610) hp (by decide +kernel) rfl; have h1 := hk.val (r := 659) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1786) (as := [.reg 1610, .reg 659]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1786]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1698 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1698) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1784) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1786) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1787) (as := [.reg 1784, .reg 1786]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1787]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1699 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1699) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1787) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1785) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1788) (as := [.reg 1787, .reg 1785]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1788]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1701 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1701) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1610) hp (by decide +kernel) rfl
  refine one h hp (o := (.mulWide 32 false)) (x := 1789) (as := [.reg 1610, .imm 2]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1789]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_wide (by omega) (by decide)).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1702 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1702) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 878) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1789) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 64)) (x := 1790) (as := [.reg 878, .reg 1789]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1790]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1817 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1817) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1610) hp (by decide +kernel) rfl; have h1 := hk.val (r := 665) hp (by decide +kernel) rfl
  refine one h hp (o := (.sub 32)) (x := 1960) (as := [.reg 1610, .reg 665]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1960]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_subm (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1818 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1818) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1960) hp (by decide +kernel) rfl; have h1 := hk.val (r := 5) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1961) (as := [.reg 1960, .reg 5]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1961]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1819 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1819) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1610) hp (by decide +kernel) rfl; have h1 := hk.val (r := 665) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .lt 32 false)) (x := 1962) (as := [.reg 1610, .reg 665]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1962]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_ltu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1820 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1820) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1610) hp (by decide +kernel) rfl; have h1 := hk.val (r := 668) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .ge 32 false)) (x := 1963) (as := [.reg 1610, .reg 668]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1963]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_geu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1821 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1821) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1961) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1963) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1964) (as := [.reg 1961, .reg 1963]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1964]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1822 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1822) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1964) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1962) hp (by decide +kernel) rfl
  refine one h hp (o := (.or 1)) (x := 1965) (as := [.reg 1964, .reg 1962]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1965]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ind_or) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1824 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1824) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 1610) hp (by decide +kernel) rfl
  refine one h hp (o := (.mulWide 32 false)) (x := 1966) (as := [.reg 1610, .imm 2]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1966]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_wide (by omega) (by decide)).trans (by omega)) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1825 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1825) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 883) hp (by decide +kernel) rfl; have h1 := hk.val (r := 1966) hp (by decide +kernel) rfl
  refine one h hp (o := (.add 64)) (x := 1967) (as := [.reg 883, .reg 1966]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1967]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact a_add ..) (fun i hi => by simp at hi)⟩

set_option maxRecDepth 100000 in
theorem l1832 (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = 1832) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7; have b8 := hb 8; have b9 := hb 9; have b10 := hb 10; 
  have h0 := hk.val (r := 14) hp (by decide +kernel) rfl; have h1 := hk.val (r := 623) hp (by decide +kernel) rfl
  refine one h hp (o := (.setp .lt 32 false)) (x := 1972) (as := [.reg 14, .reg 623]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h0, h1]; rfl) rfl rfl ⟨_, hk.move (f := 99) (u := 0) (xs := [1972]) (ex := []) hp (congrArg (· + 1) hp) (by decide +kernel) (by decide) (set_off _ _) (set_on fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact (a_ltu ..).trans (ind_congr (by omega))) (fun i hi => by simp at hi)⟩

def alu_lines : List Nat := [11, 798, 799, 800, 827, 828, 829, 834, 837, 838, 843, 846, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1068, 1069, 1075, 1076, 1192, 1193, 1194, 1195, 1196, 1198, 1199, 1313, 1314, 1315, 1316, 1317, 1319,
  1320, 1435, 1436, 1437, 1438, 1439, 1440, 1442, 1443, 1557, 1558, 1559, 1560, 1561, 1562, 1564, 1565, 1568, 1569, 1570, 1578, 1694, 1695, 1696, 1697, 1698, 1699, 1701, 1702, 1817, 1818, 1819, 1820, 1821, 1822, 1824, 1825, 1832]
theorem alus (h : Setup k d) (hk : KeepAt k g s) : ∀ p ∈ alu_lines, s.pc = p → One k d t s := by
  unfold alu_lines
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨l11 h hk, l798 h hk, l799 h hk, l800 h hk, l827 h hk, l828 h hk, l829 h hk, l834 h hk, l837 h hk, l838 h hk, l843 h hk, l846 h hk, l1053 h hk, l1054 h hk, l1055 h hk, l1056 h hk, l1057 h hk, l1058 h hk, l1059 h hk, l1060 h hk, l1061 h hk, l1062 h hk, l1063 h hk, l1068 h hk, l1069 h hk, l1075 h hk, l1076 h hk, l1192 h hk, l1193 h hk, l1194 h hk, l1195 h hk, l1196 h hk, l1198 h hk, l1199 h hk, l1313 h hk, l1314 h hk, l1315 h hk, l1316 h hk, l1317 h hk, l1319 h hk, l1320 h hk, l1435 h hk, l1436 h hk, l1437 h hk, l1438 h hk, l1439 h hk, l1440 h hk, l1442 h hk, l1443 h hk, l1557 h hk, l1558 h hk, l1559 h hk, l1560 h hk, l1561 h hk, l1562 h hk, l1564 h hk, l1565 h hk, l1568 h hk, l1569 h hk, l1570 h hk, l1578 h hk, l1694 h hk, l1695 h hk, l1696 h hk, l1697 h hk, l1698 h hk, l1699 h hk, l1701 h hk, l1702 h hk, l1817 h hk, l1818 h hk, l1819 h hk, l1820 h hk, l1821 h hk, l1822 h hk, l1824 h hk, l1825 h hk, l1832 h hk⟩
end
end Lachesis.SparseScores.Pf
