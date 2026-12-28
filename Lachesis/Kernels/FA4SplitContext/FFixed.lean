import Kernels.FA4SplitContext.FBarRegs

/-! # Fixed shared addresses independent of replies

Most of the synchronization words and the Q loads have fixed offsets.
This table also supplies the count operands at the mailbox arrivals.
The rotating K/V addresses are treated separately.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State}

private def addr (r i j off : Nat) : Live := ⟨r,i+1,j+1,fun _ => 1024+off⟩
private def one (r i : Nat) : Live := ⟨r,i+1,i+2,fun _ => 1⟩

def fixed : List Live :=
  [addr 37 30 5308 0, addr 64 57 2159 16, addr 73 73 2159 96,
   addr 83 90 2159 128, addr 85 92 2159 112, addr 94 106 2159 160,
   addr 113 135 149 256, addr 115 137 143 208, addr 125 151 157 264,
   addr 130 158 5308 2368, one 135 166, addr 137 169 5308 2376,
   ⟨141,175,176,fun _ => 512⟩, one 307 361, one 640 732, one 645 738,
   addr 841 962 1318 19456, addr 842 963 1318 35840, addr 843 964 1318 24,
   addr 844 965 1318 8, addr 845 966 1318 52224, addr 846 967 1318 68608,
   addr 847 968 1318 84992, addr 848 969 1318 3072,
   one 1118 1305, addr 1120 1307 1308 256, addr 1159 1350 1351 24, addr 1161 1352 1358 8,
   addr 1352 1570 2158 8, addr 1353 1571 2158 104, addr 1354 1572 2158 120,
   addr 1355 1573 2158 136, addr 1356 1574 2158 168, addr 1357 1575 2158 24,
   one 1660 2155, one 2977 3311, addr 3195 3553 4035 216, addr 3196 3555 4039 208,
   addr 4016 4043 4044 160, addr 4671 4652 4653 168, addr 5354 5290 5291 264,
   addr 5361 5298 5299 2368, one 5364 5302]

set_option maxHeartbeats 7500000 in
set_option maxRecDepth 65536 in
theorem fixedClosed : Live.Closed fixed := by
  have ok : (List.range 5309).all (fun pc => Live.check fixed pc (lineAt pc).2) = true := by
    decide +kernel
  exact fun pc hp => List.all_eq_true.mp ok pc (List.mem_range.mpr hp)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
theorem fixedBirth : ∀ d ∈ fixed, d.hi ≤ 5309 ∧ Live.birth fixed 0 d := by
  have all : fixed.all (fun d => Nat.ble d.hi 5309 && Live.birth fixed 0 d) = true := by
    decide +kernel
  intro d hd
  have ok := List.all_eq_true.mp all d hd
  exact ⟨Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩

theorem fixedSeed {tid x : Nat} (pc : s.pc = 31) (h : Knows s (baseRegs c tid x (tid/32))) :
    Live.Known fixed 0 s := by
  intro d hd active
  rw [pc] at active
  rcases List.mem_cons.mp hd with rfl|rest
  · exact h (x:=37) (v:=1024) rfl
  have no : fixed.tail.all (fun b => !b.on 31) = true := by decide +kernel
  have bad := List.all_eq_true.mp no d rest
  rw [active] at bad
  contradiction

theorem fixedAlong {i n : Nat} (ht : t.1.val = 1) (init : Live.Known fixed 0 s)
    (reg : body s.pc) (run : Corr.Route H t i s n z) : Live.Known fixed 0 z := by
  induction run with
  | done => exact init
  | step h _ _ ih =>
    exact ih (Live.propagate H ht fixedClosed fixedBirth reg init h) (inside H ht h reg)

end Lachesis.FA4SplitContext.Tile
