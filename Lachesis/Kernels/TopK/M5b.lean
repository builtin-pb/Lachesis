import Kernels.TopK.M5

/-! # The scatter's tree, vector by vector -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- Four scores' turns, of the pairs `u` and `w`, whose keys are `Ku` and `Kw`. -/
def four (tie : Bool) (b z L ab thr : Nat) (c0 c1 c2 c3 bt0 bt1 bt2 bt3 : Nat) (u w b0 b1 b2 b3 : Nat) (X D : Tree) : Tree :=
  slotT (tied tie b bt0 c0 (AluOp.apply (.shl 32) [u, 16]) ab) b z L c0 b0 thr (slotT (tied tie b bt1 c1 (AluOp.apply (.and 32) [u, 4294901760]) ab) b z L c1 b1 thr
    (slotT (tied tie b bt2 c2 (AluOp.apply (.shl 32) [w, 16]) ab) b z L c2 b2 thr (slotT (tied tie b bt3 c3 (AluOp.apply (.and 32) [w, 4294901760]) ab) b z L c3 b3 thr X D) D) D) D

def loB (K : Nat) : Nat := AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 4], 4095]
def hiB (K : Nat) : Nat := AluOp.apply (.shr 32 false) [K, 20]
theorem loB_eq {K : Nat} (h : K < 2 ^ 32) : loB K = lo K := lo_eq h
theorem hiB_eq {K : Nat} (h : K < 2 ^ 32) : hiB K = hi K := shr20 h

section
variable {t : Thread k}
/-- One more vector: its two pairs are turned into keys again. -/
def grp (md : Nat) (F2 T2 : Nat → Nat → Tree) (u w : Nat) : Tree :=
  .act (.pick cvF (cvI u)) fun a => .act (.pick cvF (cvI w)) fun b => br md (F2 (ky (a.getD 0 0)) (ky (b.getD 0 0))) (T2 (ky (a.getD 0 0)) (ky (b.getD 0 0)))

set_option maxRecDepth 100000 in
theorem T1120_eq (F L r118 r119 thr ab hb tot : Nat) : T1120 (t := t) F L r118 r119 thr ab hb tot =
    grp (gtU tot 2048)
      (fun K K' => four false (v41 k t) (win k t) L ab thr (v116 k t) (v125 k t) (v129 k t) (v121 k t) 0 0 0 0 r119 r118 (loB K) (hiB K) (loB K') (hiB K') (T1327 (t := t) F ab hb tot) (T1327 (t := t) F ab hb tot))
      (fun K K' => four true (v41 k t) (win k t) L ab thr (v116 k t) (v125 k t) (v129 k t) (v121 k t) (v50 k t) (v50 k t) (v50 k t) (v50 k t) r119 r118 (loB K) (hiB K) (loB K') (hiB K') (T1327 (t := t) F ab hb tot) (T1327 (t := t) F ab hb tot)) r119 r118 := by
  unfold T1120; rfl
set_option maxRecDepth 100000 in
theorem T913_eq (F L r98 r99 r118 r119 thr ab hb tot : Nat) : T913 (t := t) F L r98 r99 r118 r119 thr ab hb tot =
    grp (gtU tot 2048)
      (fun K K' => four false (v41 k t) (win k t) L ab thr (v96 k t) (v105 k t) (v109 k t) (v101 k t) 0 0 0 0 r99 r98 (loB K) (hiB K) (loB K') (hiB K') (T1120 (t := t) F L r118 r119 thr ab hb tot) (T1327 (t := t) F ab hb tot))
      (fun K K' => four true (v41 k t) (win k t) L ab thr (v96 k t) (v105 k t) (v109 k t) (v101 k t) (v50 k t) (v50 k t) (v50 k t) (v50 k t) r99 r98 (loB K) (hiB K) (loB K') (hiB K') (T1120 (t := t) F L r118 r119 thr ab hb tot) (T1327 (t := t) F ab hb tot)) r99 r98 := by
  unfold T913; rfl
set_option maxRecDepth 100000 in
theorem T706_eq (F L r78 r79 r98 r99 r118 r119 thr ab hb tot : Nat) : T706 (t := t) F L r78 r79 r98 r99 r118 r119 thr ab hb tot =
    grp (gtU tot 2048)
      (fun K K' => four false (v41 k t) (win k t) L ab thr (v76 k t) (v85 k t) (v89 k t) (v81 k t) 0 0 0 0 r79 r78 (loB K) (hiB K) (loB K') (hiB K') (T913 (t := t) F L r98 r99 r118 r119 thr ab hb tot) (T1327 (t := t) F ab hb tot))
      (fun K K' => four true (v41 k t) (win k t) L ab thr (v76 k t) (v85 k t) (v89 k t) (v81 k t) (v50 k t) (v50 k t) (v50 k t) (v50 k t) r79 r78 (loB K) (hiB K) (loB K') (hiB K') (T913 (t := t) F L r98 r99 r118 r119 thr ab hb tot) (T1327 (t := t) F ab hb tot)) r79 r78 := by
  unfold T706; rfl

theorem br_flip {x y : Nat} (X Y : Tree) : br (leU x y) X Y = br (gtU x y) Y X := by
  rw [leU, gtU, a_leu, a_gtu, br_ind, br_ind]
  split <;> split <;> first | rfl | omega

/-- The rescan that a bin of more than 2,048 scores needs. -/
noncomputable def cold {t : Thread k} (F L : Nat) : Tree := br (v52 k t) (.act (.st (.sp .shared) 4 (win k t + 9600) [0, 2048]) fun _ => T20559 (t := t) F L L) (T20559 (t := t) F L L)

/-- All sixteen scores' turns. -/
noncomputable def scat {t : Thread k} (tie : Bool) (p : Kp) (thr ab hb tot : Nat) : Tree :=
  four tie (v41 k t) (win k t) p.L ab thr (v54 k t) (v178 k t) (v184 k t) (v190 k t) (if tie then v50 k t else 0) (if tie then v50 k t else 0) (if tie then v50 k t else 0) (if tie then v50 k t else 0) (p.R 0) (p.R 1) (loB (key (p.R 0))) (hiB (key (p.R 0))) (loB (key (p.R 1))) (hiB (key (p.R 1)))
    (T706 (t := t) p.F p.L (p.R 3) (p.R 2) (p.R 5) (p.R 4) (p.R 7) (p.R 6) thr ab hb tot) (T1327 (t := t) p.F ab hb tot)

set_option maxRecDepth 100000 in
theorem T686_eq (F L r78 r79 r98 r99 r118 r119 r172 vv thr ab hb tot : Nat) : T686 (t := t) F L r78 r79 r98 r99 r118 r119 r172 thr ab hb tot =
    slotT (tied false (v41 k t) 0 (v190 k t) vv ab) (v41 k t) (win k t) L (v190 k t) r172 thr (T706 (t := t) F L r78 r79 r98 r99 r118 r119 thr ab hb tot) (T1327 (t := t) F ab hb tot) := by
  unfold T686; rfl
set_option maxRecDepth 100000 in
theorem T666_eq (F L r78 r79 r98 r99 r118 r119 r171 r172 vv thr ab hb tot : Nat) : T666 (t := t) F L r78 r79 r98 r99 r118 r119 r171 r172 thr ab hb tot =
    slotT (tied false (v41 k t) 0 (v184 k t) vv ab) (v41 k t) (win k t) L (v184 k t) r171 thr (T686 (t := t) F L r78 r79 r98 r99 r118 r119 r172 thr ab hb tot) (T1327 (t := t) F ab hb tot) := by
  unfold T666; rfl
set_option maxRecDepth 100000 in
theorem T646_eq (F L r78 r79 r98 r99 r118 r119 r153 r171 r172 vv thr ab hb tot : Nat) : T646 (t := t) F L r78 r79 r98 r99 r118 r119 r153 r171 r172 thr ab hb tot =
    slotT (tied false (v41 k t) 0 (v178 k t) vv ab) (v41 k t) (win k t) L (v178 k t) r153 thr (T666 (t := t) F L r78 r79 r98 r99 r118 r119 r171 r172 thr ab hb tot) (T1327 (t := t) F ab hb tot) := by
  unfold T646; rfl
set_option maxRecDepth 100000 in
theorem T605_eq (F L r78 r79 r98 r99 r118 r119 r155 r172 thr ab hb tot : Nat) : T605 (t := t) F L r78 r79 r98 r99 r118 r119 r155 r172 thr ab hb tot =
    slotT (tied true (v41 k t) (v50 k t) (v190 k t) r155 ab) (v41 k t) (win k t) L (v190 k t) r172 thr (T706 (t := t) F L r78 r79 r98 r99 r118 r119 thr ab hb tot) (T1327 (t := t) F ab hb tot) := by
  unfold T605; rfl
set_option maxRecDepth 100000 in
theorem T585_eq (F L r78 r79 r98 r99 r118 r119 r154 r155 r171 r172 thr ab hb tot : Nat) : T585 (t := t) F L r78 r79 r98 r99 r118 r119 r154 r155 r171 r172 thr ab hb tot =
    slotT (tied true (v41 k t) (v50 k t) (v184 k t) r154 ab) (v41 k t) (win k t) L (v184 k t) r171 thr (T605 (t := t) F L r78 r79 r98 r99 r118 r119 r155 r172 thr ab hb tot) (T1327 (t := t) F ab hb tot) := by
  unfold T585; rfl
set_option maxRecDepth 100000 in
theorem T565_eq (F L r78 r79 r98 r99 r118 r119 r138 r153 r154 r155 r171 r172 thr ab hb tot : Nat) : T565 (t := t) F L r78 r79 r98 r99 r118 r119 r138 r153 r154 r155 r171 r172 thr ab hb tot =
    slotT (tied true (v41 k t) (v50 k t) (v178 k t) r138 ab) (v41 k t) (win k t) L (v178 k t) r153 thr (T585 (t := t) F L r78 r79 r98 r99 r118 r119 r154 r155 r171 r172 thr ab hb tot) (T1327 (t := t) F ab hb tot) := by
  unfold T565; rfl

theorem scat_false (p : Kp) (thr ab hb tot : Nat) : scat (t := t) false p thr ab hb tot = slotT (tied false (v41 k t) 0 (v54 k t) (AluOp.apply (.shl 32) [p.R 0, 16]) ab) (v41 k t) (win k t) p.L (v54 k t) (loB (key (p.R 0))) thr
    (T646 (t := t) p.F p.L (p.R 3) (p.R 2) (p.R 5) (p.R 4) (p.R 7) (p.R 6) (hiB (key (p.R 0))) (loB (key (p.R 1))) (hiB (key (p.R 1))) thr ab hb tot) (T1327 (t := t) p.F ab hb tot) := by
  rw [T646_eq (vv := AluOp.apply (.and 32) [p.R 0, 4294901760]), T666_eq (vv := AluOp.apply (.shl 32) [p.R 1, 16]), T686_eq (vv := AluOp.apply (.and 32) [p.R 1, 4294901760])]
  rfl
theorem scat_true (p : Kp) (thr ab hb tot : Nat) : scat (t := t) true p thr ab hb tot = slotT (tied true (v41 k t) (v50 k t) (v54 k t) (AluOp.apply (.shl 32) [p.R 0, 16]) ab) (v41 k t) (win k t) p.L (v54 k t) (loB (key (p.R 0))) thr
    (T565 (t := t) p.F p.L (p.R 3) (p.R 2) (p.R 5) (p.R 4) (p.R 7) (p.R 6) (AluOp.apply (.and 32) [p.R 0, 4294901760]) (hiB (key (p.R 0))) (AluOp.apply (.shl 32) [p.R 1, 16]) (AluOp.apply (.and 32) [p.R 1, 4294901760]) (loB (key (p.R 1))) (hiB (key (p.R 1))) thr ab hb tot) (T1327 (t := t) p.F ab hb tot) := by
  rw [T565_eq, T585_eq, T605_eq]
  rfl

set_option maxRecDepth 100000 in
theorem T534_next (p : Kp) : (T534' (t := t) p).next [] = .act (.ld (.sp .shared) 4 4 (win k t + 1424)) fun a =>
    br (gtU (AluOp.apply (.min 32 false) [a.getD 2 0, ad (a.getD 2 0) (a.getD 1 0)]) 2048)
      (br (gtU (ad (a.getD 2 0) (a.getD 1 0)) 2048) (scat (t := t) false p (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0))) (scat (t := t) true p (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0))))
      (cold (t := t) p.F p.L) := by
  have e : (T534' (t := t) p).next [] = .act (.ld (.sp .shared) 4 4 (win k t + 1424)) fun a =>
    br (gtU (AluOp.apply (.min 32 false) [a.getD 2 0, ad (a.getD 2 0) (a.getD 1 0)]) 2048)
      (br (gtU (ad (a.getD 2 0) (a.getD 1 0)) 2048) (br (leS p.L (v54 k t)) (br (leU (loB (key (p.R 0))) (a.getD 0 0)) (.act (.atom (.alu (.add 32)) (win k t + 1280) 1) fun a' => outS (v41 k t) (v54 k t) (a'.getD 0 0) (T646 (t := t) p.F p.L (p.R 3) (p.R 2) (p.R 5) (p.R 4) (p.R 7) (p.R 6) (hiB (key (p.R 0))) (loB (key (p.R 1))) (hiB (key (p.R 1))) (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0))))
          (br (neU (loB (key (p.R 0))) (a.getD 0 0)) (.act (.atom (.alu (.add 32)) (win k t + 1408) 1) fun a' => outS (v41 k t) (v54 k t) (AluOp.apply (.add 32) [a'.getD 0 0, a.getD 1 0]) (T646 (t := t) p.F p.L (p.R 3) (p.R 2) (p.R 5) (p.R 4) (p.R 7) (p.R 6) (hiB (key (p.R 0))) (loB (key (p.R 1))) (hiB (key (p.R 1))) (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0))))
            (T646 (t := t) p.F p.L (p.R 3) (p.R 2) (p.R 5) (p.R 4) (p.R 7) (p.R 6) (hiB (key (p.R 0))) (loB (key (p.R 1))) (hiB (key (p.R 1))) (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0))))) (T1327 (t := t) p.F (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0))))
        (slotT (tied true (v41 k t) (v50 k t) (v54 k t) (AluOp.apply (.shl 32) [p.R 0, 16]) (a.getD 1 0)) (v41 k t) (win k t) p.L (v54 k t) (loB (key (p.R 0))) (a.getD 0 0)
          (T565 (t := t) p.F p.L (p.R 3) (p.R 2) (p.R 5) (p.R 4) (p.R 7) (p.R 6) (AluOp.apply (.and 32) [p.R 0, 4294901760]) (hiB (key (p.R 0))) (AluOp.apply (.shl 32) [p.R 1, 16]) (AluOp.apply (.and 32) [p.R 1, 4294901760]) (loB (key (p.R 1))) (hiB (key (p.R 1))) (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0)))
          (T1327 (t := t) p.F (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0)))))
      (cold (t := t) p.F p.L) := by unfold T534' T534; rfl
  rw [e]
  refine congrArg _ (funext fun a => ?_)
  rw [br_flip, scat_false, scat_true]; rfl
end
end Lachesis.TopK
