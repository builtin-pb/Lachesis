import Kernels.GatedDelta.Layout
import Kernels.GatedDelta.StatePath

/-! # The script of warps 4 to 7 -/

namespace Lachesis.GatedDelta
open Front Flow
namespace State
open Cue
open Inverse (cell cell_add)

/-- One chunk. `lead` says whether the thread is its warp's first, which returns the values for the warp. -/
def blockA : List Cue :=
  [w 2447 .gate false 0 0, any 2455 0 .prod, w 2456 .state false 0 0, after 2458,
   tl 2459 0 .state .s32x32b 32 0 0 0, tl 2476 0 .state .s32x32b 32 0 0 32, tl 2493 0 .state .s32x32b 32 0 0 64, tl 2510 0 .state .s32x32b 32 0 0 96,
   ts 2671 0 .rounded .s32x32b 16 0 0 192, ts 2688 0 .rounded .s32x32b 16 0 0 208, ts 2705 0 .rounded .s32x32b 16 0 0 224, ts 2722 0 .rounded .s32x32b 16 0 0 240,
   join 2723 false, join 2724 true, pre 2725, g 2727 .rounded false 0 0 .row,
   ts 2809 0 .state .s32x32b 32 0 0 0, ts 2826 0 .state .s32x32b 32 0 0 32, ts 2843 0 .state .s32x32b 32 0 0 64, ts 2860 0 .state .s32x32b 32 0 0 96, join 2861 true, g 2862 .state true 0 0 .row,
   any 2864 0 .prod, any 2865 0 .prod, any 2866 0 .prod, any 2867 0 .prod, any 2868 0 .prod, any 2869 0 .prod, any 2870 0 .prod, any 2871 0 .prod,
   any 2872 0 .gate, any 2873 0 .gate, any 2882 0 .gate, any 2890 0 .gate, any 2898 0 .gate, any 2906 0 .gate, any 2914 0 .gate, any 2922 0 .gate, any 2930 0 .gate, g 2936 .gate true 0 0 .gate,
   w 2940 .value false 0 0, rd 2948 0 .value, rd 2949 0 .value, rd 2950 0 .value, rd 2951 0 .value, rd 2954 0 .value, rd 2955 0 .value, rd 2956 0 .value, rd 2957 0 .value,
   w 2959 .ks false 0 0, after 2960, tl 2961 0 .solved .s16x256b 32 0 0 384, tl 2978 0 .solved .s16x256b 32 0 16 384, join 3027 false, g 3028 .ks true 0 0 .row,
   ts 3149 0 .rest .s16x128b 16 0 0 448, ts 3158 0 .rest .s16x128b 16 0 16 448, join 3159 true, pre 3160, g 3161 .residual false 0 0 .row,
   w 3162 .qs false 0 0, after 3163, tl 3164 0 .mixed .s16x256b 32 0 0 128, tl 3181 0 .mixed .s16x256b 32 0 16 128, ts 3278 0 .mixed .s16x256b 32 0 0 128, ts 3295 0 .mixed .s16x256b 32 0 16 128,
   join 3296 true, g 3297 .qs true 0 0 .row, w 3298 .ks false 0 1, warp 3299]
def leads (lead : Bool) : List Cue := if lead then [proxy 3301, g 3303 .value true 0 0 .warp] else []
def blockB : List Cue :=
  [after 3304, tl 3305 0 .solved .s16x256b 32 0 0 384, tl 3362 0 .solved .s16x256b 32 0 16 384, join 3419 false, g 3421 .ks true 0 1 .row,
   ts 3472 0 .rest .s16x128b 16 0 0 448, ts 3521 0 .decayed .s16x128b 16 0 0 480, ts 3530 0 .rest .s16x128b 16 0 16 448, ts 3579 0 .decayed .s16x128b 16 0 16 480,
   join 3580 true, pre 3581, g 3582 .correction false 0 0 .row, g 3583 .decayed false 0 0 .row, w 3587 .output true 0 0,
   w 3593 .qs false 0 1, after 3594, tl 3595 0 .mixed .s16x256b 32 0 0 128, tl 3612 0 .mixed .s16x256b 32 0 16 128,
   wr 3699 0 .output, wr 3704 0 .output, wr 3709 0 .output, wr 3714 0 .output, wr 3720 0 .output, wr 3725 0 .output, wr 3730 0 .output, wr 3735 0 .output,
   proxy 3736, g 3737 .qs true 0 1 .row, g 3738 .output false 0 0 .row]
def block (lead : Bool) : List Cue := blockA ++ leads lead ++ blockB

/-- Before a task's chunks: the state comes from its slot. The block's first thread says so for all. -/
def opening (first : Bool) : List Cue :=
  [w 2230 .state true 0 0, after 2231, ts 2300 0 .state .s32x32b 32 0 0 0, ts 2340 0 .state .s32x32b 32 0 0 32, ts 2380 0 .state .s32x32b 32 0 0 64, ts 2421 0 .state .s32x32b 32 0 0 96, join 2422 true, bar 2423 .state] ++
    if first then [g 2426 .state false 0 0 (.fixed 0)] else []
/-- After them, at the count that the next task begins with: the lines are 3,700 less than the text's. -/
def closing : List Cue :=
  [w 50 .state false 0 0, after 51, tl 58 0 .state .s32x32b 32 0 0 0, tl 83 0 .state .s32x32b 32 0 0 32, tl 105 0 .state .s32x32b 32 0 0 64, tl 127 0 .state .s32x32b 32 0 0 96, join 149 false, pre 150, g 152 .state true 0 0 .row]

/-- The row and column that thread `p` names in the values and in the output. -/
def spot (p pc : Nat) : Nat × Nat := match pc with
  | 2948 | 3699 => (row p, col p) | 2949 | 3704 => (row p + 16, col p) | 2950 | 3709 => (row p + 32, col p) | 2951 | 3714 => (row p + 48, col p)
  | 2954 | 3720 => (row p, col p + 16) | 2955 | 3725 => (row p + 16, col p + 16) | 2956 | 3730 => (row p + 32, col p + 16) | 2957 | 3735 => (row p + 48, col p + 16)
  | _ => (0,0)

def layout : Layout := ⟨fun p pc => let s := spot (p-128) pc; cell 0 s.1 s.2,fun _ => .matrix true 4⟩

def rowed : List Nat := [2948,2949,2950,2951,2954,2955,2956,2957]
def rowed' : List Nat := [3699,3704,3709,3714,3720,3725,3730,3735]

def fitOk (p pc : Nat) : Bool := Nat.beq (layout.off (128+p) pc % 16) 0 && Nat.ble (layout.off (128+p) pc + 16) 16384
def clearOk (p pc : Nat) : Bool := (layout.spans (128+p) pc).tails.all fun
  | [] => true
  | a :: l => l.all fun b => Nat.ble (a.1+a.2) b.1 || Nat.ble (b.1+b.2) a.1
/-- The thread that writes a pair of bytes of the output. -/
def threadAt (x : Nat) : Nat := let a := 2*x; let b := a ^^^ ((a/8) &&& 112); let i := b/128; let j := b%128/2; 64*(i/64) + 32*(j/32%2) + 4*(j%8) + i%8/2
def writeOk (p pc : Nat) : Bool := (layout.spans (128+p) pc).all fun r => Nat.beq (r.1%2) 0 && Nat.beq r.2 2 && Nat.ble (r.1+r.2) 16384 && Nat.beq (threadAt (r.1/2)) p
def checks (p : Nat) : Bool := (rowed ++ rowed').all (fitOk p) && rowed'.all (clearOk p) && rowed'.all (writeOk p)

set_option maxRecDepth 100000 in
theorem apart : ((List.range 128).all checks) = true := by decide +kernel
theorem checked {p : Nat} (hp : p < 128) : checks p = true := List.all_eq_true.mp apart p (List.mem_range.mpr hp)

theorem own_op {k : KLaunch} {t : Thread k} {n pc : Nat} (hp : 128 ≤ t.2.val) : Own.op t.2 n pc = Code.at_ pc (values (t.2-128) 0 n ++ stored (t.2-128) 0 n) := by rw [Own.op,Own.code,ite_eq_right (by omega)]

set_option maxRecDepth 100000 in
theorem addrs {p n : Nat} (hp : 128 ≤ p) : (∀ pc ∈ rowed, Own.addr p n pc = value n + layout.off p pc) ∧ ∀ pc ∈ rowed', Own.addr p n pc = output n + layout.off p pc := by
  have ad {pc a : Nat} (h : (match Code.at_ pc (values (p-128) 0 n ++ stored (p-128) 0 n) with
    | some (.ld _ o _) | some (.st _ o _) | some (.ldm _ o _) | some (.stm _ o _) => o
    | _ => 0) = a) : Own.addr p n pc = a := by
    rw [← h,Own.addr,Own.op,Own.code,ite_eq_right (by omega)]; rfl
  have v {pc i j : Nat} (h : Own.addr p n pc = cell (value n) i j) (hs : layout.off p pc = cell 0 i j) : Own.addr p n pc = value n + layout.off p pc := by
    rw [h,cell_add (by unfold value; omega),hs]
  have o {pc i j : Nat} (h : Own.addr p n pc = cell (output n) i j) (hs : layout.off p pc = cell 0 i j) : Own.addr p n pc = output n + layout.off p pc := by
    rw [h,cell_add (by unfold output; omega),hs]
  constructor
  · repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨v (ad rfl) rfl,?_⟩
  · repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨o (ad rfl) rfl,?_⟩

set_option maxRecDepth 100000 in
theorem shapes {p n : Nat} (hp : 128 ≤ p) : ∀ pc ∈ rowed ++ rowed', ∃ o, Own.op p n pc = some o ∧ o.shape = layout.shape pc ∧ o.shape.real = true := by
  have code : ∀ pc, Own.op p n pc = Code.at_ pc (values (p-128) 0 n ++ stored (p-128) 0 n) := fun pc => by rw [Own.op,Own.code,ite_eq_right (by omega)]
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨⟨_,(code _).trans rfl,rfl,rfl⟩,?_⟩

/-- The lines of the values and of the output reach what the layout says. -/
theorem laid {p n : Nat} (hp : 128 ≤ p ∧ p < 256) : (∀ pc ∈ rowed, layout.At p n pc { zone := .value, part := .own pc }) ∧
    ∀ pc ∈ rowed', layout.At p n pc { zone := .output, part := .own pc, write := true } := by
  refine ⟨fun pc h => ?_,fun pc h => ?_⟩
  · exact layout.at_ p pc (ok := fun x : Nat => x/32 = p/32 ∧ 128 ≤ x) ⟨rfl,hp.1⟩ (fun q hq => by omega) (fun x hx => (addrs hx.2).1 pc h) (shapes hp.1 pc (List.mem_append_left _ h))
  · exact layout.at_ p pc (ok := fun x : Nat => x/32 = p/32 ∧ 128 ≤ x) ⟨rfl,hp.1⟩ (fun q hq => by omega) (fun x hx => (addrs hx.2).2 pc h) (shapes hp.1 pc (List.mem_append_right _ h))

variable {k : KLaunch} {t : Thread k} {n : Nat}

theorem fits (hp : 128 ≤ t.2.val ∧ t.2.val < 256) : ∀ pc ∈ rowed ++ rowed', Tree.Spells.Fit t n pc := by
  intro pc hpc q hq
  have ck := checked (p := 32*(t.2.val/32)+q-128) (by omega)
  simp only [checks,Bool.and_eq_true] at ck
  have ck := List.all_eq_true.mp ck.1.1 _ hpc
  simp only [fitOk,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,show 128+(32*(t.2.val/32)+q-128) = 32*(t.2.val/32)+q by omega] at ck
  rcases List.mem_append.mp hpc with h | h
  · rw [((laid hp).1 pc h).addr q hq]
    have st := Use.start_fit (n := n) (u := { zone := .value, part := .own pc }) rfl
    simp only [show Zone.size .value = 16384 from rfl] at st
    omega
  · rw [((laid hp).2 pc h).addr q hq]
    have st := Use.start_fit (n := n) (u := { zone := .output, part := .own pc, write := true }) rfl
    simp only [show Zone.size .output = 16384 from rfl] at st
    omega

theorem clears (hp : 128 ≤ t.2.val ∧ t.2.val < 256) : ∀ pc ∈ rowed', Own.Clear t.2 n pc := by
  intro pc hpc
  have ck := checked (p := t.2.val-128) (by omega)
  simp only [checks,Bool.and_eq_true] at ck
  have ck := List.all_eq_true.mp ck.1.2 _ hpc
  rw [clearOk,show 128+(t.2.val-128) = t.2.val by omega] at ck
  exact ((laid hp).2 pc hpc).clear ck

end State
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.State.fits
#print axioms Lachesis.GatedDelta.State.clears
