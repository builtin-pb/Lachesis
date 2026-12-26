import Front.Litmus
import Proofs.Kit.Sample

/-!
# `multimem`: an access in each memory

The step of `Instr.multimem` on two memories, the sums `Reduction.gives` admits, and where a launch's multimem addresses
come from (`Launched.multi`), each decided beside a wrong reading. The programs, with the B300's records (T1850 to
T1859), are `litmus/launches/`'s, `*multimem*` and `*ld-reduce*`.
-/

namespace Lachesis.Tests.Multimem

open Front

/-! ## The step -/

/-- Two memories: bytes 0–15 each at an address of its own, 1000 and 2000, both at the multimem address 4096. -/
def env : Env Nat Nat :=
  { code := [], tid := 0, ctaSize := 1, cluSize := 1, leader := fun _ => 0, policy := fun _ => false,
    bar := fun _ => 0, round := fun _ => 0, meet := fun _ _ => 0,
    locate := fun _ al n => if n % al = 0 ∧ (1000 ≤ n ∧ n < 1016 ∨ 2000 ≤ n ∧ n < 2016) then some n else none
    multi := [1000, 2000].map fun b al n => if n % al = 0 ∧ 4096 ≤ n ∧ n < 4112 then some (b + (n - 4096)) else none }

/-- The step's one stage, and register 0 after it, told that own read `j` returns `vs[j]` and picking `x` for a load's
register. -/
def run (i : Instr Nat) (vs : List Nat := []) (x : Nat := 0) : Option (List (Ev Nat) × Option Nat) :=
  (Instr.step env {} ⟨fun j => .num (vs.getD j 0), fun _ _ => .num 0, fun _ => none⟩
    ⟨fun j => if j = vs.length then x else 0, fun _ _ _ => none⟩ i).map fun (r, s) => (r.own.flatten, s.regs 0)

/-- A release `.v2.bf16`, or a `.bf16x2`, is four release stores, an element's in each memory, in one stage. Wrong
readings separated: one store at two places, the first element in both places of a memory, a stage for each memory. -/
theorem st_each : run (.multimem 2 2 (.imm 4100) (.st (.strong .release .sys) (.imm 0x20001))) = some
      ([([1004, 1005], 1), ([1006, 1007], 2), ([2004, 2005], 1), ([2006, 2007], 2)].map fun (l, v) =>
        .acc ⟨l, .write (.strong .release .sys) v⟩, none) ∧
    ((Instr.step env {} ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ ⟨fun _ => 0, fun _ _ _ => none⟩
      (.multimem 2 2 (.imm 4100) (.st .weak (.imm 0)))).map (·.1.own.length)) = some 1 := by decide

/-- A reduction is an atomic update in each memory, each on what it read there. -/
theorem red_each : run (.multimem 4 1 (.imm 4096) (.red (.strong (.relaxed, .relaxed) .sys) (.add 32) (.imm 5))) [7, 9] = some
      ([([1000, 1001, 1002, 1003], 7), ([2000, 2001, 2002, 2003], 9)].map fun (l, v) =>
        .acc ⟨l, .rmw (.strong (.relaxed, .relaxed) .sys) (.atom (.alu (.add 32)) [5] 4) none (.num v)⟩, none) := by decide

/-- A load reads each memory, and its register is the reduction and nothing else: element by element across the
memories, not memory by memory. -/
theorem load_reduces :
    let i : Instr Nat := .multimem 2 2 (.imm 4096) (.ldReduce .weak (.int (.add 16)) 0)
    (run i [1, 2, 10, 20] (11 + 2 ^ 16 * 22)).map (·.2) = some (some (11 + 2 ^ 16 * 22)) ∧
      run i [1, 2, 10, 20] (3 + 2 ^ 16 * 30) = none ∧ run i [1, 2, 10, 20] 11 = none := by decide

/-- There is a step only at a multimem address whose bytes are all there, aligned to the whole access: none at a
memory's own address, off its alignment, or past the end. An ordinary access has none at the multimem address. -/
theorem where_it_steps :
    ([4096, 4104, 1000, 4100, 4112, 4108].map fun n => (run (.multimem 4 2 (.imm n) (.st .weak (.imm 0)))).isSome) =
      [true, true, false, false, false, false] ∧
    [1000, 4096].map (fun n => (run (.st .weak (.sp .global) 4 (.imm n) [.imm 0])).isSome) = [true, false] := by decide

/-! ## A sum's value -/

/-- One of a list's values that a sum of format `f`, accumulated in `acc`, may have. -/
def sums (f acc : Float.Fmt) (xs ns : List Nat) : List Nat := ns.filter ((Reduction.sum f acc).gives xs)

/-- **Either neighbour of the exact sum** (T1859): 1 + 3/1024 in `.bf16` is 1 or 1 + 2^-7, no value next to them, and no
NaN; an exact sum is itself, negative ones too. Wrong readings separated: round to nearest, any value. -/
theorem neighbours :
    sums Float.bf16 Float.f32 [0x3f80, 0x3b40] [0x3f7f, 0x3f80, 0x3f81, 0x3f82, 0x7fc0, 0xbf80] = [0x3f80, 0x3f81] ∧
    sums Float.bf16 Float.f32 [0xbf80, 0xbb40] [0xbf7f, 0xbf80, 0xbf81, 0xbf82] = [0xbf80, 0xbf81] ∧
    sums Float.f32 Float.f32 [0x3fc00000, 0x40100000] [0x406fffff, 0x40700000, 0x40700001] = [0x40700000] := by native_decide

/-- **Three memories**: 1, 2^-24 and 2^-60 in `.f32` give 1 when each addition rounds to nearest, in every order, and
1 + 2^-23 when the exact sum does, as the B300's do: both are admitted, and 1 + 2^-22, both additions rounding up, but no
more. The precision of the accumulation counts: 1, 2^-9 and −1 in `.bf16` may be 0, 2^-7 or between when accumulated in
`.bf16`, but only 2^-9 in `.f32`. -/
theorem accumulates :
    sums Float.f32 Float.f32 [0x3f800000, 0x33800000, 0x21800000] [0x3f7fffff, 0x3f800000, 0x3f800001, 0x3f800002, 0x3f800003] =
      [0x3f800000, 0x3f800001, 0x3f800002] ∧
    sums Float.bf16 Float.bf16 [0x3f80, 0x3b00, 0xbf80] [0, 0x3b00, 0x3c00, 0x3c01] = [0, 0x3b00, 0x3c00] ∧
    sums Float.bf16 Float.f32 [0x3f80, 0x3b00, 0xbf80] [0, 0x3b00, 0x3c00, 0x3c01] = [0x3b00] := by native_decide

/-- **Four memories**: the additions need not run from the left. Added in pairs, each addition to nearest, 2^23 + 1, 2^23,
−(2^23 + 2) and −(2^23 + 1) give −4, which no order of one running sum does within its bounds. -/
theorem pairs :
    let rn := fun a b => (AluOp.flt .add Float.f32 1 .rn false false).apply [a, b]
    rn (rn 0x4b000001 0x4b000000) (rn 0xcb000002 0xcb000001) = 0xc0800000 ∧
      sums Float.f32 Float.f32 [0x4b000001, 0x4b000000, 0xcb000002, 0xcb000001] [0xc0a00000, 0xc0800000, 0xc0000000, 0, 0x3f800000] =
        [0xc0800000, 0xc0000000, 0] := by native_decide

/-- A subnormal sum may be flushed, a normal one not; an overflow is the infinity or the largest number; and a NaN or
an infinity among the values leaves the sum open. -/
theorem corners :
    sums Float.f32 Float.f32 [0x00400000, 0] [0, 1, 0x00400000, 0x80000000] = [0, 1, 0x00400000, 0x80000000] ∧
    sums Float.f32 Float.f32 [0x00800000, 0] [0, 0x007fffff, 0x00800000] = [0x00800000] ∧
    sums Float.f32 Float.f32 [0x7f7fffff, 0x7f7fffff] [0x7f7ffffe, 0x7f7fffff, 0x7f800000, 0x7fc00000] = [0x7f7fffff, 0x7f800000] ∧
    [[0x7fc00000, 0], [0x7f800000, 0xff800000]].all fun xs => sums Float.f32 Float.f32 xs [0, 0x7fc00000] = [0, 0x7fc00000] := by
  native_decide

/-- **A load always has a result**, whatever it is told: on every pair of these values, zeros, subnormals, the ends of
the range, infinities and a NaN among them, some number is admitted, the exact sum rounded to nearest among them where
it is one. -/
theorem total :
    let vs := [0, 0x8000, 1, 0x8001, 0x007f, 0x0080, 0x8080, 0x3f80, 0xbf80, 0x3b40, 0x7f7f, 0xff7f, 0x7f80, 0xff80, 0x7fc0]
    vs.all fun a => vs.all fun b =>
      let near := (Float.bf16.round .rn false false ((Float.bf16.ex false a).add .rn (Float.bf16.ex false b))).getD 0x7fc0
      sums Float.bf16 Float.f32 [a, b] [near] = [near] := by native_decide

/-! ## The launch's addresses -/

/-- A launch alone has no multimem address, so a claim about one (`KernelClaim`) is about none. -/
theorem alone (ℓ : KLaunch) (d : KDecoded) (c t : Nat) : (ℓ.env d c t).multi = [] := rfl

def text : String := ".version 8.6\n.target sm_103a\n.address_size 64\n.entry k() { ret; }"

/-- A launch of `k` on a device whose own memory is mapped at 2^32, and a multimem address at `b` of memories `m` and
`m'`. -/
def launched (d : KDecoded) (b m m' : Nat) : Launched :=
  { d, ℓ := { grid := (1, 1, 1), block := (1, 1, 1), dyn := 0, args := [], arch := Env.b300, leader := fun _ _ _ => 0,
              policy := fun _ => false, allocs := [⟨2 ^ 32, 64, fun _ => none⟩] },
    memory := fun j => [0, m, m'].getD j 0, multi := [(b, 64), (b, 64)] }

def S (d : KDecoded) (b m m' : Nat) : Launches := ⟨[launched d b m m'], fun _ _ => none⟩

/-- **The address is the proxy**: byte 4 of memory 0 at the multimem address, and at its own; byte 4 of memory 1, at the
one address of both. An ordinary access names no byte at the multimem address. -/
theorem places : (decodeKernelText text).toOption.any fun d =>
    let s := S d (2 ^ 33) 0 1
    let e := s.prog.env ⟨⟨0, by simp [s, S]⟩, ⟨0, by simp [s, S, launched, KLaunch.nctas, PTX.vol]⟩,
      ⟨0, by simp [s, S, launched, KLaunch.nthreads, PTX.vol]⟩⟩
    let at_ := fun l => (s.host.mapped.map (· l))
    (e.multi.map fun f => (f 4 (2 ^ 33 + 4)).bind at_) = [some ((none, .heap 0 4), 2 ^ 33), some ((none, .heap 1 4), 2 ^ 33)] &&
      (e.locate (.sp .global) 4 (2 ^ 32 + 4)).bind at_ = some ((none, .heap 0 4), 2 ^ 32) &&
      (e.locate (.sp .global) 4 (2 ^ 33 + 4)).isNone && (e.multi.filterMap fun f => f 4 (2 ^ 32 + 4)).isEmpty := by native_decide

/-- **A host makes such a launch**: a multimem address of two memories, apart from the launch's allocation, is admitted, so
that a claim about launches (`LaunchesClaim`) that allows them is about some. -/
theorem admitted : ∃ d, decodeKernelText text = .ok d ∧ (S d (2 ^ 33) 0 1).Admits [d] := by
  have h : (decodeKernelText text).toOption.any fun d => let g := launched d (2 ^ 33) 0 1
      g.ℓ.checkAdmits d && ({ g.ℓ with allocs := g.ℓ.allocs ++ [⟨2 ^ 33, 64, fun _ => none⟩] } : KLaunch).checkAdmits d && d.V.vars.isEmpty := by
    native_decide
  cases hd : decodeKernelText text with
  | error e => rw [hd] at h; cases h
  | ok d =>
    simp only [hd, Except.toOption, Option.any_some, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨d, rfl, by simp [S], fun g hg => ?_, fun k g hk => ?_⟩
    · obtain rfl := List.mem_singleton.1 hg
      refine ⟨.head _, KLaunch.admits_of_check h1, fun v hv => ?_, fun j A hA => ?_, fun p hp => ?_, by simp [launched]⟩
      · change v ∈ d.V.vars at hv; rw [List.isEmpty_iff.1 h3] at hv; cases hv
      · rcases j with _ | j
        · cases hA; rfl
        · simp [launched] at hA
      · obtain rfl : p = (2 ^ 33, 64) := by simpa [launched] using hp
        exact KLaunch.admits_of_check h2
    · rcases k with _ | k
      · cases hk; exact ⟨fun p hp => by simp [launched] at hp, fun p hp => by simp [launched] at hp⟩
      · simp [S] at hk

/-- No host gives a multimem address two places in one memory. -/
theorem distinct (d : KDecoded) (b m : Nat) (ds : List KDecoded) : ¬(S d b m m).Admits ds := by
  rintro ⟨-, h, -⟩
  simpa [S, launched] using (h (launched d b m m) (by simp [S])).2.2.2.2.2

/-- Nor one that overlaps an allocation, where an ordinary access would name the allocation's byte. -/
theorem apart (d : KDecoded) (m m' : Nat) (ds : List KDecoded) : ¬(S d (2 ^ 32 + 32) m m').Admits ds := by
  rintro ⟨-, h, -⟩
  have := ((h (launched d (2 ^ 32 + 32) m m') (by simp [S])).2.2.2.2.1 (2 ^ 32 + 32, 64) (by simp [launched])).apart 0 1 _ _ rfl rfl
    (by decide)
  simp [launched] at this

/-- **A litmus file's**: a variable of two `alias` lines is a multimem address, with a byte in each of two memories and
none for an ordinary access; of one, another address of one memory, which no `multimem` instruction takes; and the same
line twice, which would name one memory twice, is no file. -/
theorem lines :
    let of := fun (xs : String) => (readLitmus ("decl .global .u32 x;\ndecl .global .u32 y;\ndecl .global .u32 g;\n" ++ xs ++
      "launch 0\nthread 0 0\n  ld.global.u32 %r1, [g];\n")).toOption.bind fun r => do
        let e := (← r.d.threads.head?).env
        let n := (← r.V.vars.find? (·.name == "g")).base
        pure ((e.locate (.sp .global) 4 n).isSome, (e.multi.filterMap fun f => f 4 n).length)
    [of "alias g x\nalias g y\n", of "alias g x\n", of "alias g x\nalias g x\n"] = [some (false, 2), some (true, 0), none] := by
  native_decide

#print axioms st_each
#print axioms red_each
#print axioms load_reduces
#print axioms where_it_steps
#print axioms neighbours
#print axioms accumulates
#print axioms pairs
#print axioms corners
#print axioms total
#print axioms alone
#print axioms places
#print axioms admitted
#print axioms distinct
#print axioms apart
#print axioms lines

end Lachesis.Tests.Multimem
