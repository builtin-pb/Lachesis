import Proofs.Small.T04.Theorem
import Proofs.Small.MbHandoff.Kernel

/-!
# t04's dynamic shared memory, decided on both sides

t04's array `s` is the kernel's `.extern .shared` array (`T04.decoded_s`): its bytes are the launch's dynamic shared
memory (`KLaunch.dyn`, `KDecoded.vars`), and each thread stores a 4-byte slot at `1024 + 4 * %tid.x`, so t04's
theorems ask `4 * B ≤ D` (`hdyn`), 4 bytes a thread. One launch, one CTA of 8 threads summing the 4 words of `Ain`
into `Aout` (threads 4 to 7, past the count, add 0), at `D` bytes, decides the premise on both sides:
* `enough`: at 32 bytes, `4 * 8`, no run is undefined and no admitted execution faults (`T04.defined`,
  `T04.no_fault`);
* `short`: at 28 bytes, 4 too few, thread 7 skips its load (index 7 past the count 4) and stops at its slot's store,
  whose address 1052 names no byte (`s` ends at `1024 + 28`, `locate_past`): a run stuck there has an admitted
  execution, so the launch is undefined (`Prog.Undefined`).

A kernel naming no `.extern .shared` array reads no `dyn` (`KLaunch.prog_dyn`): `unaffected` decides it for the
mbarrier hand-off, whose program and contract are the same at every size.
-/

namespace Lachesis.T04Dyn

open Lachesis Lachesis.Exec Lachesis.T04
open Lachesis.Front hiding ld st

set_option linter.unusedSectionVars false

/-- One CTA of 8 threads over the 4 words at 4096, the output at 8192, with `D` bytes of dynamic shared memory. -/
abbrev launch (D : Nat) : KLaunch := KLaunch.line 1 8 D [4096, 8192, 4] [Ain, Aout]

/-- The contract admits the launch at every size: its buffers are apart, below the shared window (`sharedGeneric`) a
generic address names no declared variable's byte (`KDecoded.Is.locateIn_eq`), and t04 has no `try_cancel`. -/
theorem admits {d : KDecoded} (hd : decodeKernelText text = .ok d) (D : Nat) : (launch D).Admits d := by
  have hD := KDecoded.is_of decoded hd
  have hdirs := KDecoded.dirs_of (by native_decide : (decodeKernelText text).toOption.map (·.dirs) = some []) hd
  refine ⟨by simp [KLaunch.line], by simp [KLaunch.line], by simp [KLaunch.line, hD.params, params], fun q a h => ?_,
    by simp [KLaunch.line, Ain, Aout], fun k k' A A' hk hk' hne => ?_, fun A hA c' t' m h1 h2 => ?_,
    by simp [KLaunch.line], by simp [KLaunch.line], KLaunch.single rfl hD.peers
      (by rw [hdirs]; exact (by decide : PTX.Launchable [] false (1, 1, 1) (8, 1, 1) (1, 1, 1)))⟩
  · simp only [hD.params, params, KLaunch.line, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rcases k with _ | _ | k <;> rcases k' with _ | _ | k' <;> simp_all [KLaunch.line, Ain, Aout] <;>
      (obtain rfl := hk; obtain rfl := hk'; first | exact .inl (by decide) | exact .inr (by decide))
  · simp only [KLaunch.line, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl <;> simp only [Ain, Aout] at h1 h2 <;>
      rw [hD.locateIn_eq (.inl rfl) (by rfl), ite_eq_right (by simp only [sharedGeneric]; omega)]

/-- The buffers: 4 host-written words at 4096, the output word at 8192. -/
theorem buffers : Buffers 1 8 [4096, 8192, 4] [Ain, Aout] :=
  ⟨4096, 8192, 4, Ain, Aout, rfl, by simp, by simp, by norm_num, by norm_num, by simp [Ain], by simp [Ain],
    fun _ _ _ => rfl, by simp [Aout], by simp [Aout], by norm_num, by norm_num⟩

/-! ## Enough: a slot for each thread -/

/-- **At 32 bytes, a slot for each of the 8 threads, t04 neither is undefined nor faults**: no run is undefined, and no admitted execution of
runs of its threads faults. -/
theorem enough {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    ¬((launch 32).prog d).Undefined ∧
      ∀ runs : Th 1 8 32 [4096, 8192, 4] [Ain, Aout] → List (StepOut Loc),
        (∀ th, ∃ s, Run ((launch 32).env d th.1 th.2) ((launch 32).env d th.1 th.2).start (runs th) s) →
        ∀ (E : Type) (X : Exec (ids (Th 1 8 32 [4096, 8192, 4] [Ain, Aout]) Nat Nat Loc) E),
          ((launch 32).prog d).Executes runs X → X.Admitted → ¬X.Faulty :=
  ⟨defined hd (admits hd 32) (by decide) buffers,
    fun _ hrun _ _ hx hadm => no_fault hd (admits hd 32) (by decide) buffers hrun hx hadm⟩

#print axioms enough

/-! ## Short: 4 bytes too few -/

/-- **Past the launch's dynamic shared bytes, `s` names no byte**: the decode's one `.shared` variable is `s` at 1024
(`decoded_s`), `ℓ.dyn` bytes long at the launch (`KDecoded.vars`), so a shared address from `1024 + ℓ.dyn` on,
inside the CTA's window, reaches nothing. -/
theorem locate_past {d : KDecoded} (hd : decodeKernelText text = .ok d) (ℓ : KLaunch) (single : ℓ.cluster = (1, 1, 1))
    (c t al : Nat) {a : Nat} (ha : 1024 + ℓ.dyn ≤ a) (ha' : a < 2 ^ 24) : (ℓ.env d c t).locate (.sp .shared) al a = none := by
  have h := decoded_s
  rw [hd] at h
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hext, v₀, hvs₀, hn, -, -, hb⟩ : d.ext = some "s" ∧ ∃ v : Var, d.V.vars.filter (·.space == .shared) = [v] ∧
      v.name = "s" ∧ v.size = 0 ∧ v.align = 16 ∧ v.base = 1024 := by simpa using h
  have hvs : (d.vars ℓ.dyn).vars.filter (·.space == .shared) = [{ v₀ with size := ℓ.dyn }] := by
    rw [d.vars_shared, hvs₀]; simp [hext, hn]
  have hw : a < PTX.ctaSharedWindow := ha'
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, KLaunch.clusters, single, Vars.locateIn,
    Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw, Clusters.rank_one, ite_true, Vars.locate, hvs]
  simp [hb]
  omega

/-- Thread 7's records to its slot's store: the parameters' loads (4096, 8192, the count 4), the index 7 past the
count, so the branch past the input's load, then the slot's address (lines 14 to 16). -/
def recs7 : List (StepOut Loc) := pre (.num 4096) (.num 8192) (.num 4) ++ [e, e, e]

/-- Its events: the parameters' loads. -/
theorem pos7 : positions recs7 = [(0, 0, 0, .acc ⟨p0, .read .weak .ret (.num 4096)⟩),
    (1, 0, 0, .acc ⟨p1, .read .weak .ret (.num 8192)⟩), (2, 0, 0, .acc ⟨p2, .read .weak .ret (.num 4)⟩)] := rfl

/-- Thread 7. -/
def T7 : Th 1 8 28 [4096, 8192, 4] [Ain, Aout] := (⟨0, by decide⟩, ⟨7, by decide⟩)

/-- The runs: thread 7's to its slot's store, every other thread's none. -/
def runs (t : Th 1 8 28 [4096, 8192, 4] [Ain, Aout]) : List (StepOut Loc) := if t = T7 then recs7 else []

set_option hygiene false in
/-- The state's line, read off the code `hcode`, and the next state computed. -/
local macro "fline" : tactic => `(tactic| (
  refine Run.fwd hcode ?_
  simp only [TState.adv, TState.set, Env.start, hen, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, body]))

set_option hygiene false in
/-- The model's step on the line. -/
local macro "fdo" : tactic => `(tactic| (
  simp (config := { decide := true }) [step, Guard.eval, Instr.step, loadStep, Env.elems_one,
    List.length_eq_one_iff, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    TState.num, TState.val, AluOp.arity, AluOp.gives, AluOp.unspec, Option.isSome_iff_exists, e, ld, hp0, hp1, hp2, hiN, hiC, hiT, hw,
    Loaded, AluOp.apply, ofInt, product, Instr.mask]))

/-- One step of the run. -/
local macro "fstep" : tactic => `(tactic| (fline; fdo))
/-- One step of the run taking the choice `w`. -/
local macro "fstepw " w:term : tactic => `(tactic| (fline; refine ⟨$w, ?_⟩; fdo))

set_option maxHeartbeats 4000000 in
/-- **Thread 7 stops at its slot's store**: its run reaches line 17, `st.shared.f32 [%r5]` at 1052, where the launch's
28 bytes name nothing, so no step is valid. -/
theorem run7 {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    ∃ sf, Run ((launch 28).env d 0 7) ((launch 28).env d 0 7).start recs7 sf ∧
      ¬Exited ((launch 28).env d 0 7) sf ∧ ∀ r s', ¬Valid ((launch 28).env d 0 7) sf r s' := by
  have hD := KDecoded.is_of decoded hd
  have hcode := (KLaunch.kenv (launch 28) d 0 7).code_is hD
  have hinit := (KLaunch.kenv (launch 28) d 0 7).initial_is hD
  have hiN : ((launch 28).env d 0 7).initial 0 = some 8 := by rw [hinit] <;> rfl
  have hiC : ((launch 28).env d 0 7).initial 1 = some 0 := by rw [hinit] <;> rfl
  have hiT : ((launch 28).env d 0 7).initial 2 = some 7 := by rw [hinit] <;> rfl
  have hp0 : ((launch 28).env d 0 7).bytes (.sp .param) 8 8 262144 = some p0 :=
    (KLaunch.kenv (launch 28) d 0 7).bytes_is hD (q := params[0]) (by simp [params])
  have hp1 : ((launch 28).env d 0 7).bytes (.sp .param) 8 8 524288 = some p1 :=
    (KLaunch.kenv (launch 28) d 0 7).bytes_is hD (q := params[1]) (by simp [params])
  have hp2 : ((launch 28).env d 0 7).bytes (.sp .param) 4 4 786432 = some p2 :=
    (KLaunch.kenv (launch 28) d 0 7).bytes_is hD (q := params[2]) (by simp [params])
  have hpast : ((launch 28).env d 0 7).bytes (.sp .shared) 4 4 1052 = none := by
    simp [Env.bytes, locate_past hd (launch 28) rfl 0 7 4 (a := 1052) (by decide) (by decide)]
  have hw : ((launch 28).env d 0 7).window = 0 := by simp [KLaunch.env, Front.threadEnv]
  have hen : ((launch 28).env d 0 7).entry = 0 := rfl
  simp only [recs7, pre, List.cons_append, List.nil_append]
  fstepw [(.num 4096, 4096)]
  fstepw [(.num 8192, 8192)]
  fstepw [(.num 4, 4)]
  iterate 10 fstep
  refine ⟨_, rfl, by simp [Exited, hcode, body, TState.adv, TState.set], fun r s' hv => ?_⟩
  unfold Valid at hv
  simp only [hcode, TState.adv, TState.set, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, body] at hv
  simp (config := { decide := true }) [step, Guard.eval, Instr.step, Env.elems_one, TState.num, TState.val, Option.isSome_iff_exists, ofInt, hpast, hw] at hv

/-- **At 28 bytes, 4 too few, t04 is undefined**: thread 7 stops at its slot's store (`run7`), every other thread
before its first line; the records are plain and thread 7's alone access memory (`Solo`), so its loads read the
arguments in an admitted execution (`Real.solo_admitted`), and no warp instance is met. -/
theorem short {d : KDecoded} (hd : decodeKernelText text = .ok d) : ((launch 28).prog d).Undefined := by
  have hℓ := admits hd 28
  have h7 : runs T7 = recs7 := by simp [runs]
  have hplain : ∀ r ∈ recs7, r.Plain := by
    simp only [recs7, pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro r ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
      simp [StepOut.Plain, Ev.Plain, e, ld, p0, p1, p2]
  have hs : Solo runs T7 :=
    ⟨fun t r hr => by unfold runs at hr; split at hr <;> simp_all, fun t ht r hr => by simp [runs, ht] at hr⟩
  have hadm := Real.solo_admitted hs fun i fp u hm => by
    rw [h7, pos7] at hm
    simp only [List.mem_cons, Prod.mk.injEq, Ev.acc.injEq, Access.mk.injEq, Op.read.injEq, List.not_mem_nil, or_false] at hm
    have hno : ∀ i' fp' n, (i', 0, 0, Ev.acc ⟨fp', .write .weak n⟩) ∈ positions (runs T7) → False := by
      intro i' fp' n h; rw [h7, pos7] at h; simp at h
    rcases hm with ⟨rfl, -, -, rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl, -, -, rfl⟩
    · exact ⟨fun i' fp' n h => (hno i' fp' n h).elim, by simp [p0], (List.nodup_range).map fun _ _ h => by cases h; rfl,
        KLaunch.init_num (param_bytes hd hℓ (a := 4096) (by simp)).1, (param_inits hd hℓ (by simp)).symm⟩
    · exact ⟨fun i' fp' n h => (hno i' fp' n h).elim, by simp [p1], (List.nodup_range).map fun _ _ h => by cases h; rfl,
        KLaunch.init_num (param_bytes hd hℓ (a := 8192) (by simp)).1, (param_inits hd hℓ (by simp)).symm⟩
    · exact ⟨fun i' fp' n h => (hno i' fp' n h).elim, by simp [p2], (List.nodup_range).map fun _ _ h => by cases h; rfl,
        KLaunch.init_num (param_bytes hd hℓ (a := 4) (by simp)).1, (param_inits hd hℓ (by simp)).symm⟩
  obtain ⟨sf, g, hnx, hnv⟩ := run7 hd
  have hruns : ((launch 28).prog d).Runs runs := by
    refine Prog.runs_of ((KDecoded.is_of decoded hd).noCancel (by simp [body])) (fun t => ?_)
      (KLaunch.met_plain hs.plain)
    by_cases ht : t = T7
    · subst ht; rw [h7]; exact ⟨sf, g⟩
    · exact ⟨_, by simp only [runs, ht, ite_false]; rfl⟩
  exact Prog.OrdinaryFailure.undefined ⟨runs, hruns, ⟨T7, sf, by rw [h7]; exact g, hnx, hnv⟩, _, _,
    Real.executes (P := (launch 28).prog d) fun t r hr => StepOut.Closed.of_nil (hs.plain t r hr).1, hadm⟩

#print axioms short

/-! ## A kernel without an `.extern .shared` array -/

/-- **The mbarrier hand-off reads no dynamic shared memory**: it names no `.extern .shared` array
(`MbHandoff.decoded_ext`), so at every size its launch's program and contract are those at none. -/
theorem unaffected {d : KDecoded} (hd : decodeKernelText MbHandoff.text = .ok d) (B D : Nat) (allocs : List Alloc) :
    (KLaunch.line 1 B D [] allocs).prog d = (KLaunch.line 1 B 0 [] allocs).prog d ∧
      ((KLaunch.line 1 B D [] allocs).Admits d ↔ (KLaunch.line 1 B 0 [] allocs).Admits d) := by
  have h := MbHandoff.decoded_ext
  rw [hd] at h
  have he : d.ext = none := by simpa [Except.toOption] using h
  exact ⟨KLaunch.prog_dyn he (KLaunch.line 1 B 0 [] allocs) D, KLaunch.admits_dyn he (KLaunch.line 1 B 0 [] allocs) D⟩

#print axioms unaffected

/-! ## The `.extern .shared` arrays the decode takes

T1011 records where the machines place one dynamic window, not how two `.extern .shared` arrays share it; ptxas places a
sized one in declaration order (CO, `litmus/admission/sized-extern-shared-array-not-covered`). The decode takes one
unsized array an instruction names and refuses the rest (`Vars.of`). -/

/-- A kernel storing `v` through `.extern .shared` declarations `decls`, naming `a` and, where `both`, `b`. -/
def extKern (decls : String) (both : Bool) : String := "
.version 8.7
.target sm_100a
.address_size 64
" ++ decls ++ "
.visible .entry ke(.param .u32 ke_param_0)
{
  .reg .b32 %r<4>;
  ld.param.u32 %r1, [ke_param_0];
  mov.u32 %r2, a;
  st.shared.u32 [%r2], %r1;
" ++ (if both then "  mov.u32 %r3, b;
  st.shared.u32 [%r3], %r1;
" else "") ++ "  ret;
}
"

/-- The decode's array, or its error. -/
def extOf (text : String) : String ⊕ Option String :=
  match decodeKernelText text with
  | .error e => .inl e
  | .ok d => .inr d.ext

/-- The refusal's message. -/
def refusal : String := "not covered: .extern .shared declarations other than one unsized array (T1011)"

/-- Two arrays named: refused. -/
theorem two_refused : extOf (extKern ".extern .shared .align 16 .b8 a[];\n.extern .shared .align 16 .b8 b[];" true) =
    .inl refusal := by native_decide

/-- An array with an extent: refused. -/
theorem sized_refused : extOf (extKern ".extern .shared .align 16 .b8 a[64];" false) = .inl refusal := by
  native_decide

/-- Two declared, one named: the named one is the launch's dynamic memory, the other laid out nowhere. -/
theorem one_named : extOf (extKern ".extern .shared .align 16 .b8 a[];\n.extern .shared .align 16 .b8 b[];" false) =
    .inr (some "a") := by native_decide

#print axioms two_refused
#print axioms sized_refused
#print axioms one_named

/-! ## The dynamic window's size, byte unit and placement (`KLaunch.locate`)

Four kernel texts decide where `.extern .shared` sits and ends (`KLaunch.locate`; a store whose address names no byte is
undefined, `short`), separating a 48 KiB cap (`past48k_locate`), an element-count reading of `KLaunch.dyn`
(`u32_bytes_locate`), and an unaligned, fixed-alignment or declaration-order placement after static `.shared` bytes
(`after_static_locate`, `extern_first_locate`; T1011). -/

/-- The decode's shared byte at `a` in CTA 0 under `D` dynamic shared bytes (`none` when the decode fails). -/
def shAt (text : String) (D a : Nat) : Option (Option Loc) :=
  (decodeKernelText text).toOption.map fun d => (KLaunch.line 1 1 D [] []).locate d 0 0 (.sp .shared) 1 a

/-- Byte `b` of CTA 0's `.shared` variable `v`, in a kernel that decodes. -/
def shByte (v : String) (b : Nat) : Option (Option Loc) := some (some (.byte v (some (0, none)) b))

def past48kText : String :=
  ".version 8.7\n.target sm_90\n.address_size 64\n.extern .shared .align 1024 .b8 s[];\n" ++
  ".visible .entry ke()\n{\n  .reg .b32 %r<2>;\n  mov.u32 %r1, 7;\n  st.shared.u32 [s+49152], %r1;\n  ret;\n}\n"

def u32BytesText : String :=
  ".version 8.7\n.target sm_90\n.address_size 64\n.extern .shared .align 16 .u32 s[];\n" ++
  ".visible .entry ke()\n{\n  .reg .b32 %r<2>;\n  mov.u32 %r1, 7;\n  st.shared.u32 [s+4], %r1;\n  ret;\n}\n"

def afterStaticText (st al : Nat) : String :=
  s!".version 8.7\n.target sm_90\n.address_size 64\n.shared .align 4 .b8 st[{st}];\n.extern .shared .align {al} .b8 dyn[];\n" ++
  ".visible .entry ke()\n{\n  .reg .b32 %r<2>;\n  mov.u32 %r1, 7;\n  st.shared.u32 [st], %r1;\n  st.shared.u32 [dyn], %r1;\n  ret;\n}\n"

def externFirstText (st al : Nat) : String :=
  s!".version 8.7\n.target sm_90\n.address_size 64\n.extern .shared .align {al} .b8 dyn[];\n.shared .align 4 .b8 st[{st}];\n" ++
  ".visible .entry ke()\n{\n  .reg .b32 %r<2>;\n  mov.u32 %r1, 7;\n  st.shared.u32 [st], %r1;\n  st.shared.u32 [dyn], %r1;\n  ret;\n}\n"

/-- No 48 KiB cap: last byte inside and first byte past `s` at 49,152 and 49,156 dynamic bytes. -/
theorem past48k_locate :
    shAt past48kText 49152 50175 = shByte "s" 49151 ∧
    shAt past48kText 49152 50176 = some none ∧
    shAt past48kText 49156 50179 = shByte "s" 49155 ∧
    shAt past48kText 49156 50180 = some none := by
  and_intros <;> native_decide

/-- `KLaunch.dyn` counts bytes, not `.u32` elements: last byte inside and first byte past `s` at 4 and 8 dynamic bytes. -/
theorem u32_bytes_locate :
    shAt u32BytesText 4 1027 = shByte "s" 3 ∧
    shAt u32BytesText 4 1028 = some none ∧
    shAt u32BytesText 8 1031 = shByte "s" 7 ∧
    shAt u32BytesText 8 1032 = some none := by
  and_intros <;> native_decide

/-- Placement after 4, 16, 1,008 and 1,024 static `.shared` bytes at `.align 16` and `.align 1024` (T1011): last static
byte, first byte after `st` (padding `none`, or `dyn` byte 0 where contiguous), last byte inside `dyn` and first byte
past at 4 dynamic bytes. -/
theorem after_static_locate :
    shAt (afterStaticText 4 16) 4 1027 = shByte "st" 3 ∧
    shAt (afterStaticText 4 16) 4 1028 = some none ∧
    shAt (afterStaticText 4 16) 4 1043 = shByte "dyn" 3 ∧
    shAt (afterStaticText 4 16) 4 1044 = some none ∧
    shAt (afterStaticText 4 1024) 4 1027 = shByte "st" 3 ∧
    shAt (afterStaticText 4 1024) 4 1028 = some none ∧
    shAt (afterStaticText 4 1024) 4 2051 = shByte "dyn" 3 ∧
    shAt (afterStaticText 4 1024) 4 2052 = some none ∧
    shAt (afterStaticText 16 16) 4 1039 = shByte "st" 15 ∧
    shAt (afterStaticText 16 16) 4 1040 = shByte "dyn" 0 ∧
    shAt (afterStaticText 16 16) 4 1043 = shByte "dyn" 3 ∧
    shAt (afterStaticText 16 16) 4 1044 = some none ∧
    shAt (afterStaticText 16 1024) 4 1039 = shByte "st" 15 ∧
    shAt (afterStaticText 16 1024) 4 1040 = some none ∧
    shAt (afterStaticText 16 1024) 4 2051 = shByte "dyn" 3 ∧
    shAt (afterStaticText 16 1024) 4 2052 = some none ∧
    shAt (afterStaticText 1008 16) 4 2031 = shByte "st" 1007 ∧
    shAt (afterStaticText 1008 16) 4 2032 = shByte "dyn" 0 ∧
    shAt (afterStaticText 1008 16) 4 2035 = shByte "dyn" 3 ∧
    shAt (afterStaticText 1008 16) 4 2036 = some none ∧
    shAt (afterStaticText 1008 1024) 4 2031 = shByte "st" 1007 ∧
    shAt (afterStaticText 1008 1024) 4 2032 = some none ∧
    shAt (afterStaticText 1008 1024) 4 2051 = shByte "dyn" 3 ∧
    shAt (afterStaticText 1008 1024) 4 2052 = some none ∧
    shAt (afterStaticText 1024 16) 4 2047 = shByte "st" 1023 ∧
    shAt (afterStaticText 1024 16) 4 2048 = shByte "dyn" 0 ∧
    shAt (afterStaticText 1024 16) 4 2051 = shByte "dyn" 3 ∧
    shAt (afterStaticText 1024 16) 4 2052 = some none ∧
    shAt (afterStaticText 1024 1024) 4 2047 = shByte "st" 1023 ∧
    shAt (afterStaticText 1024 1024) 4 2048 = shByte "dyn" 0 ∧
    shAt (afterStaticText 1024 1024) 4 2051 = shByte "dyn" 3 ∧
    shAt (afterStaticText 1024 1024) 4 2052 = some none := by
  and_intros <;> native_decide

/-- `.extern .shared` declared before static `.shared` still sits after `st` (T1011). -/
theorem extern_first_locate :
    shAt (externFirstText 4 16) 4 1027 = shByte "st" 3 ∧
    shAt (externFirstText 4 16) 4 1028 = some none ∧
    shAt (externFirstText 4 16) 4 1043 = shByte "dyn" 3 ∧
    shAt (externFirstText 4 16) 4 1044 = some none := by
  and_intros <;> native_decide

#print axioms past48k_locate
#print axioms u32_bytes_locate
#print axioms after_static_locate
#print axioms extern_first_locate

end Lachesis.T04Dyn
