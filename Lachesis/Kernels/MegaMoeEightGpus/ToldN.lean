import Kernels.MegaMoeEightGpus.Told4

/-! # The three announcements: their lines, looked up -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- One of the three rounds, by its lines and registers: `ld` the block's count, `ad` the add, `st` what it read, `br` the test, `pr` the way to the expert's rank, `pu` the store of the rank's count, `fe` the fence, `re` the add to the rank's sum. -/
structure Turn3 where (K ld rl ad aa sa ra st br rb tg pr ap rp pu av vs x fe re rr y head : Nat)
def turns3 : List Turn3 := [⟨0, 327, 218, 332, 222, 219, 223, 333, 336, 225, 363, 352, 240, 241, 355, 243, 232, 234, 356, 362, 248, 245, 317⟩, ⟨1, 365, 250, 368, 252, 251, 253, 369, 372, 255, 400, 389, 271, 272, 392, 274, 263, 265, 393, 399, 279, 276, 363⟩, ⟨2, 402, 281, 405, 283, 282, 284, 406, 409, 286, 437, 426, 302, 303, 429, 305, 294, 296, 430, 436, 310, 307, 400⟩]
/-- The word of the thread's expert in the table that begins at byte `o`. -/
def exT (o : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.unary .mov (.var 1)) (.lit 8))) (.lit o)) 64 0
/-- What the rank sends, and its mark. -/
def sumT (a b : Nat) : Term := .binary (.or 64) (.binary (.and 64) (.binary (.add 64) (.var a) (.var b)) (.lit 4294967295)) (.lit 4294967296)
/-- The word for this rank among the counts of the expert, and the expert's sum, in the buffer that lies `d` further. -/
def tell_putT (X : Term) (d : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.shl 64) (.binary (.add 64) X (.var 2684)) (.lit 3))) (.var d)) (.lit 17152)) 64 0
def redT (Y : Term) (d : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.binary (.add 64) (.var 1036) Y) (.var d)) (.lit 33536)) 64 0

theorem turn_lines1 : ∀ x ∈ turns3, line x.ld = (none, .ld .weak (.sp .shared) 4 [x.rl] (.disp 217 32 ((512 * x.K : Nat) : Int))) ∧ line x.ad = (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 8 (.alu (.add 64)) x.ra (.disp x.aa 64 0) [.reg x.sa]) ∧
    line x.st = (none, .st .weak (.sp .shared) 4 (.disp 217 32 ((512 * x.K : Nat) : Int)) [.reg x.ra]) := by decide +kernel
theorem turn_lines2 : ∀ x ∈ turns3, line x.br = (some (x.rb, true), .bra x.tg) ∧ line x.pr = (none, .ld .weak (.sp .param) 8 [x.rp] (.disp x.ap 64 8)) ∧
    line x.pu = (none, .st (.strong .relaxed .sys) (.sp .global) 8 (.disp x.av 64 0) [.reg x.vs]) := by decide +kernel
theorem turn_lines3 : ∀ x ∈ turns3, line x.fe = (none, .fence .aliased) ∧ line x.re = (none, .red (.strong (.relaxed, .release) .sys) (.sp .global) 8 1 (.alu (.add 64)) (.disp x.rr 64 0) [.reg x.vs]) := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
theorem turn_heads : ∀ x ∈ turns3, headOf x.br = x.head ∧ headOf x.re = x.head ∧ headOf x.pu = x.head ∧ headOf x.ad = x.head ∧ headOf x.st = x.head ∧ headOf x.pr = x.head ∧ x.head < x.ld ∧ x.ad = x.ld + (x.ad - x.ld) ∧ x.ld < x.ad ∧ x.ad + 1 = x.st ∧ x.st < x.br ∧ x.br < x.pr ∧ x.pr < x.pu ∧ x.pu + 1 = x.fe ∧ x.fe < x.re ∧ x.re + 1 = x.tg ∧ 317 ≤ x.head ∧ x.tg ≤ 437 ∧ x.K < 3 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
theorem turn_terms : ∀ x ∈ turns3, rd (bankAt x.ad) (.disp x.aa 64 0) = some (exT (768 + 1024 * x.K)) ∧ rd (bankAt x.ad) (.reg x.sa) = some (.binary (.or 64) (.var (ans x.ld 0)) (.lit 4294967296)) ∧ rd (bankAt x.st) (.reg x.ra) = some (.var (ans x.ad 0)) ∧
    look (bankAt x.br) x.rb = some (.binary (.setp .ne 64 false) (.binary (.and 64) (.var (ans x.ad 0)) (.lit 18446744069414584320)) (.lit 631360192512)) ∧ rd (bankAt x.pu) (.reg x.vs) = some (sumT (ans x.ad 0) (ans x.ld 0)) ∧ rd (bankAt x.re) (.reg x.vs) = some (sumT (ans x.ad 0) (ans x.ld 0)) := by decide +kernel
theorem turn_far : ∀ x ∈ turns3, ((rd (bankAt x.pu) (.reg x.x)).any fun X => decide (rd (bankAt x.pu) (.disp x.av 64 0) = some (tell_putT X (ans x.pr 0)))) = true ∧ ((rd (bankAt x.re) (.reg x.y)).any fun Y => decide (rd (bankAt x.re) (.disp x.rr 64 0) = some (redT Y (ans x.pr 0)))) = true := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
theorem turn_nums : ∀ x ∈ turns3, isAt x.ld (.disp 217 32 ((512 * x.K : Nat) : Int)) [] (fun w r l _ => r * 2 ^ 24 + 1024 + 4 * (32 * w + l + 128 * x.K)) = true ∧ isAt x.st (.disp 217 32 ((512 * x.K : Nat) : Int)) [] (fun w r l _ => r * 2 ^ 24 + 1024 + 4 * (32 * w + l + 128 * x.K)) = true ∧
    isAt x.pr (.disp x.ap 64 8) [] (fun w _ l _ => 2 ^ 18 * (3 + 1) + 8 * ((32 * w + l + 128 * x.K) / 48 + 1)) = true ∧ isAt x.pu (.reg x.x) [] (fun w _ l _ => 8 * ((32 * w + l + 128 * x.K) % 48)) = true ∧ isAt x.re (.reg x.y) [] (fun w _ l _ => 8 * ((32 * w + l + 128 * x.K) % 48)) = true := by decide +kernel
/-- Where the last lane's lines lie. -/
theorem turn_late : ∀ x ∈ turns3, 324 ≤ x.pu ∧ x.pu < 437 ∧ 324 ≤ x.re ∧ x.re < 437 := by decide +kernel
theorem turn_free : ∀ x ∈ turns3, ∀ p ∈ [x.pu, x.re], (Term.binary (.setp .ne 64 false) (.binary (.and 64) (.var (ans x.ad 0)) (.lit 18446744069414584320)) (.lit 631360192512)).avoids (ans x.br 0) (ans p 8) = true := by decide +kernel
theorem turn_roles : ∀ x ∈ turns3, ∀ p ∈ [x.ld, x.ad, x.st, x.br, x.pr, x.pu, x.fe, x.re], roleAt p = 255 := by decide +kernel
theorem turn_once : ∀ x ∈ turns3, onceOk 485 [x.ld] [(x.ld + 1, 486)] = true ∧ onceOk 485 [x.ad] [(x.ad + 1, 486)] = true ∧ onceOk 485 [x.st] [(x.st + 1, 486)] = true ∧ onceOk 485 [x.pu] [(x.pu + 1, 486)] = true ∧ onceOk 485 [x.re] [(x.re + 1, 486)] = true := by decide +kernel
/-- The lines at which warp 0 sets the counts to 0: a lane twelve of them. -/
theorem zero_lines : ∀ m < 12, line (153 + 3 * m) = (none, .st .weak (.sp .shared) 4 (.disp 121 32 ((128 * m : Nat) : Int)) [.imm 0]) ∧ isAt (153 + 3 * m) (.disp 121 32 ((128 * m : Nat) : Int)) [] (fun _ r l _ => r * 2 ^ 24 + 1024 + 4 * (l + 32 * m)) = true ∧ roleAt (153 + 3 * m) = 3 := by decide +kernel
theorem zero_once : ∀ m < 12, onceOk 277 [153 + 3 * m] [(153 + 3 * m + 1, 278)] = true := by decide +kernel
theorem z277 : ∀ q < tlen, potOk (tab [(0, 277, 0)]) [(277, 1)] q = true := tab_ok (by decide +kernel)
theorem dom323 : domOk 323 [(324, 437)] = true := by decide +kernel

/-- The ways to the barriers: which lines come before a head. -/
theorem edges277 : predT 277 = [126, 137, 142, 147, 149, 155, 158, 161, 164, 167, 170, 173, 176, 179, 182, 185, 187, 276] ∧ (∀ p ∈ predT 277, p ∈ [126, 137, 142, 147, 276] → roleAt p % 4 = 0) ∧
    (∀ p ∈ [149, 155, 158, 161, 164, 167, 170, 173, 176, 179, 182, 185], (match line p with | (some (r, true), .bra 277) => (look (bankAt p) r).any fun t => tryAt p t fun _ _ _ _ v => Nat.beq v 0 | _ => false) = true) ∧ (cutOf 277).isSome = true ∧ headOf 187 = 148 := by decide +kernel
theorem edges_pass : predT 317 = [294, 316] ∧ predT 313 = [302, 308, 312] ∧ predT 485 = [441, 484] ∧ predT 481 = [449, 456, 462, 480] ∧ (∀ p ∈ [313, 317, 363, 400, 437, 481, 485], (cutOf p).isSome = true) ∧ headOf 319 = 317 ∧ headOf 316 = 313 ∧ headOf 440 = 437 ∧ headOf 484 = 481 := by decide +kernel
theorem skip_tests : (line 294 = (some (192, true), .bra 317) ∧ (look (bankAt 294) 192).any (fun t => sameT (strip t) (.binary (.setp .ge 32 false) baseT (.var 2388))) = true) ∧ (line 441 = (some (311, true), .bra 485) ∧ (look (bankAt 441) 311).any (fun t => sameT (strip t) (.binary (.setp .ge 32 false) baseT (.var 2388))) = true) := by decide +kernel
theorem wide_tests : (line 322 = (some (213, true), .bra 437) ∧ look (bankAt 322) 213 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 1)) (.lit 383))) ∧ (line 364 = (some (249, true), .bra 437) ∧ look (bankAt 364) 249 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 1)) (.lit 255))) ∧ (line 401 = (some (280, true), .bra 437) ∧ look (bankAt 401) 280 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 1)) (.lit 127))) := by decide +kernel

/-! ## The barriers' rounds at the lines of the count -/
theorem ct0 : ∀ q < tlen, potOk (tab [(0, 320, 0), (320, 441, 1), (441, 531, 2)]) ((barLs 0).map fun K => (K, 1)) q = true := tab_ok (by decide +kernel)
theorem ct1 : ∀ q < tlen, potOk (tab [(0, 531, 0)]) ((barLs 1).map fun K => (K, 1)) q = true := tab_ok (by decide +kernel)
/-- All that comes behind line 319 for the count's lanes. -/
theorem late0 : domOk 319 [(320, 1088), (6487, 6492)] = true := by decide +kernel
theorem tell_late1 : domOk 440 [(441, 1088), (6487, 6492)] = true := by decide +kernel
theorem bar0_far : ∀ p ∈ barLs 0, p = 319 ∨ p = 440 ∨ 851 ≤ p := by decide
theorem ct1' : ∀ q < tlen, potOk (tab [(0, 531, 0), (531, 785, 1), (6487, 6492, 1), (785, 829, 2)]) ((barLs 1).map fun K => (K, 1)) q = true := tab_ok (by decide +kernel)
theorem clear_lines : ∀ K < 3, line (791 + 3 * K) = (none, .st .weak (.sp .global) 8 (.disp 606 64 ((768 + 1024 * K : Nat) : Int)) [.imm 0]) ∧ rd (bankAt (791 + 3 * K)) (.disp 606 64 ((768 + 1024 * K : Nat) : Int)) = some (.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.unary .mov (.var 1)) (.lit 8))) 64 ((768 + 1024 * K : Nat) : Int)) := by decide +kernel
theorem clear_roles : ∀ p ∈ [791, 794, 797], roleAt p = 255 := by decide +kernel
end Lachesis.MegaMoeEightGpus
