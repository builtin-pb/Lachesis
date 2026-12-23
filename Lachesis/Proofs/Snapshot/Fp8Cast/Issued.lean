import Proofs.Snapshot.Fp8Cast.Launch
import Proofs.Snapshot.Shared.Project.Provenance
import Proofs.Snapshot.Shared.Project.Stretch
import Proofs.Snapshot.Shared.Project.Writes

/-! # What the cast writes, whatever its threads do past a failure

A thread that has failed may go on (`Prog.Later`), and what it writes then counts. Six lines write global memory, each
through a register computed at lines that always have a step from registers nothing else writes. So the addresses are
the launch's in every record issued. -/

namespace Lachesis.Project
open Front Flow Warp

section Heap
variable {ℓ : KLaunch} {d : KDecoded} {c t k b : Nat} {s z : State} {i : Instr Nat} {r : StepOut Loc} {w : Bool}

/-- Lines that name no address of global memory, or only read there. -/
def sparesHeap : Instr Nat → Bool
  | .alu .. | .shfl .. | .bra .. | .fence .. | .bar .. | .groupCommit .. | .asyncWait .. | .exit | .mbInit .. | .mbInval ..
  | .waitLoop .. | .arrive _ (.sp .shared) .. | .st _ (.sp .shared) .. | .ld .. => true
  | .cpBulk (.sp .shared) _ _ _ (.bytes _) (some _) none false => true
  | _ => false

/-- The environment with no address of global memory: a line that still steps there names none. -/
private def hideGlobal (e : Env Nat Loc) : Env Nat Loc :=
  { e with locate := fun w => match w with | .sp .global | .generic => fun _ _ => none | _ => e.locate w }

private theorem no_heap {w : Win} {al n : Nat} : (hideGlobal (ℓ.env d c t)).locate w al n ≠ some (.heap k b) := by
  have byte {V : Vars} {c t : Nat} {sp : Space} {al n : Nat} : V.locate c t sp al n ≠ some (.heap k b) := fun h => by
    obtain ⟨v,-,h⟩ := List.exists_of_findSome?_eq_some h
    split at h <;> cases h
  have named {w : Win} (ne : w ≠ .generic) : (d.vars ℓ.dyn).locateIn ℓ.clusters c t w al n ≠ some (.heap k b) := fun h => by
    unfold Vars.locateIn at h
    split at h <;> first | exact ne rfl | exact byte h | (split at h <;> first | exact byte h | contradiction | cases h)
  intro h
  rcases w with _|sp|_
  · cases h
  · by_cases g : sp = .global
    · subst g; cases h
    · exact named (w := .sp sp) (by simp) (by cases sp <;> first | exact (g rfl).elim | exact h)
  · exact named (w := .cluster) (by decide) h

/-- Such a line writes no allocation's byte. -/
theorem Touch.heap (hit : Touch r (.heap k b) true) (run : Took (ℓ.env d c t) s i r z) : sparesHeap i = false := by
  by_contra spare
  rw [Bool.not_eq_false] at spare
  have shared {al k' n : Nat} {ls : List Loc} (h : (ℓ.env d c t).bytes (.sp .shared) al k' n = some ls) :
      Loc.heap k b ∉ ls := fun hl => by
    obtain ⟨j,-,h⟩ := Pipeline.bytes_mem h hl
    exact no_heap (w := .sp .shared) h
  by_cases ld : i matches .ld ..
  · cases i <;> try contradiction
    exact Touch.load_only run hit
  by_cases wl : i matches .waitLoop ..
  · cases i <;> try contradiction
    exact Touch.wait_only run hit
  by_cases cp : i matches .cpBulk ..
  · obtain ⟨x,hx⟩ := run
    unfold sparesHeap at spare
    split at spare <;> try contradiction
    obtain ⟨ls,ld,lm,v,w,-,hd,hm,rfl,-⟩ := step_cpBulk hx
    rcases hit with ⟨hs,ha,-,-⟩|⟨hu,ha,hl,wr⟩
    · simp [tileRec] at hs; subst hs; simp at ha
    · simp [tileRec,Access.signal] at hu; subst hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · cases wr
      · exact shared hd hl
      · exact shared hm hl
  obtain ⟨x,hx⟩ := run
  have same : Instr.step (hideGlobal (ℓ.env d c t)) s i x = some (r,z) := by
    rw [← hx]
    unfold sparesHeap at spare
    split at spare <;> first | contradiction | rfl
  have miss : ∀ wr, ¬Placed (hideGlobal (ℓ.env d c t)) i wr (.heap k b) := by
    rintro wr (⟨w,al,n,loc,-⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨p,peer,address⟩)
    · exact no_heap loc
    on_goal 5 =>
      change (if d.paired then some (pairOf ℓ.clusters c) else none) = some p at peer
      split at peer <;> cases peer
      rcases address with hand|⟨v,hv⟩
      · cases hand
      · cases v <;> simp [pairOf] at hv
    all_goals cases he
  have fp := instr_fp same
  rcases hit with ⟨hs,ha,hl,-⟩|⟨hu,ha,hl,-⟩
  · obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := fp.meetAt miss (k := p) (j := q) (by rw [hp]; exact hq) hl
    cases eq
  · exact miss _ (fp.1 _ hu _ ha _ hl)

end Heap

section Sinks
variable {L : Type} {s z : State} {e : Env Nat L} {r : StepOut L} {l : L}

/-- A bulk copy out writes the bytes from its destination on. -/
theorem Touch.drain {dst src k : Src Nat} {a n : Nat} (hit : Touch r l true)
    (run : Took e s (.cpBulk (.sp .global) (.sp .shared) dst src (.bytes k) none none false) r z)
    (hd : s.val e dst = some a) (hk : s.val e k = some n) : ∃ j < n % 2^32, e.locate (.sp .global) 1 (a+j) = some l := by
  obtain ⟨x,hx⟩ := run
  obtain ⟨b,hs⟩ : ∃ b, s.val e src = some b := by
    cases hs : s.val e src with
    | none => simp [Instr.step,hs,hd] at hx
    | some b => exact ⟨b,rfl⟩
  obtain ⟨ls,ld,v,-,h,rfl,-⟩ := Pipeline.step_drain hd hs hk hx
  rcases hit with ⟨hs,ha,-,-⟩|⟨hu,ha,hl,wr⟩
  · simp [storeRec] at hs; subst hs; simp at ha
  · simp [storeRec] at hu; subst hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · cases wr
    · exact Pipeline.bytes_mem h hl

/-- An atomic writes the bytes from its address on. -/
theorem Touch.atom {o op d xs} {sp : Win} {k v : Nat} {a : Src Nat} (hit : Touch r l true)
    (run : Took e s (.atom o sp k op d a xs) r z) (ha : s.val e a = some v) : ∃ j < k, e.locate sp 1 (v+j) = some l := by
  obtain ⟨_,hx⟩ := run
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hx
  obtain ⟨fp,h,_,_,_,_,rfl,_⟩ := hx
  rcases hit with ⟨hs,hb,m,_⟩|⟨hu,_⟩
  · cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact Pipeline.bytes_mem h m
  · contradiction

end Sinks

/-! ## Registers over a range of lines -/

namespace Trace
variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} (x : Trace e rs) {p q d n : Nat}

/-- Register `d` holds `n` whenever the thread is past line `p`, up to line `q`. -/
def Keeps (p q d n : Nat) : Prop := ∀ j ≤ rs.length, p < (x.st j).pc → (x.st j).pc ≤ q → (x.st j).regs d = some n

variable {x}

theorem Keeps.alu {o : AluOp} {args : List (Src Nat)} {vs : List Nat} (start : x.st 0 = e.start) (entry : e.entry = 0)
    (cert : Interval.check ⟨p+1,q,[d]⟩ e.code) (site : e.code[p]? = some (none,.alu o d args))
    (read : ∀ k ≤ rs.length, (x.st k).pc = p → args.mapM ((x.st k).val e) = some vs) (eq : o.apply vs = n)
    (ar : args.length = o.arity := by rfl) (det : o.unspec vs = none := by rfl) : x.Keeps p q d n := fun j le lo hi =>
  eq ▸ x.calculate start entry le cert site lo hi (fun k lt pc => read k (by omega) pc) ar det

/-- A parameter's load always has a step, and gives the argument. -/
theorem Keeps.param {ℓ : KLaunch} {D : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)}
    {x : Trace ((ℓ.prog D).env t) rs} {stride a : Nat} {sem : Strength Rd} (start : x.st 0 = ((ℓ.prog D).env t).start)
    (entry : ((ℓ.prog D).env t).entry = 0) (admits : ℓ.Admits D) (names : (D.V.vars.map (·.name)).Nodup)
    (inputs : ∀ i r z, rs[i]? = some r → Valid ((ℓ.prog D).env t) (x.st i) r z → ParamOk (paramVal D ℓ) ((ℓ.prog D).env t) (x.st i) r)
    (cert : Interval.check ⟨p+1,q,[d]⟩ D.body) (site : D.body[p]? = some (none,.ld sem (.sp .param) 8 [d] (.imm a)))
    (slot : slotAt stride D 8 1 a) (eq : ℓ.args.getD (a / stride - 1) 0 / 256^(a % stride) % 256^8 = n) : x.Keeps p q d n := by
  intro j le lo hi
  obtain ⟨k,lt,pc,-,carry⟩ := Interval.source x cert (by rw [start]; exact entry) le lo hi
  have line : ((ℓ.prog D).env t).code[(x.st k).pc]? = some (none,.ld sem (.sp .param) 8 [d] (.imm a)) := by rw [pc]; exact site
  have clean := x.unfaulted start (by omega) line rfl
  obtain ⟨ls,hls⟩ := Option.isSome_iff_exists.mp (slotAt.footprint (ℓ := ℓ) (t := t) slot)
  have ready : Ready _ (x.st k) := Can.valid line rfl clean ⟨[(.num 0,0)],⟨_,_,by
    simp [Instr.step,loadStep,TState.val,hls,Loaded]; exact ⟨rfl,rfl⟩⟩⟩
  have row := List.getElem?_eq_getElem (show k < rs.length by omega)
  have valid := ready.valid (x.step row)
  obtain ⟨cs,hc⟩ := took line rfl clean valid
  obtain ⟨len,all⟩ := slotAt.load (sem := sem) (ds := [d]) slot admits names (inputs _ _ _ row valid) line rfl hc
  obtain ⟨⟨v,m⟩,rfl⟩ := List.length_eq_one_iff.mp len
  have hm := all 0 _ rfl
  simp only [Nat.zero_mul,Nat.add_zero] at hm
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hc
  obtain ⟨_,_,_,_,_,_,-,hc⟩ := hc
  rw [carry d List.mem_cons_self,← hc,← eq,← hm]
  simp [TState.set,TState.adv]

end Trace
end Lachesis.Project

namespace Lachesis.Cast
open Front Flow Pipeline Project

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Every line but six writes no allocation's byte. -/
private theorem sinks : (program.body.zipIdx.all fun l => sparesHeap l.1.2 || [300,552,807,1049,1093,1102].contains l.2) = true := by
  by_reduction

theorem no_param_writes : (program.body.all fun gi => !Warp.writesParam gi.2) = true := by by_reduction

/-- Ranges of lines and a register: each is entered from the line before it alone, and none of its lines writes the
register. -/
private def spans : List (Nat × Nat × Nat) :=
  [(0,12,0),(2,296,3),(3,1092,4),(4,1101,5),(13,13,12),(14,296,13),(297,1045,248),(300,300,250),(549,552,460),(552,552,463),
    (805,807,675),(807,807,677),(1046,1049,878),(1049,1049,881),(1093,1093,918),(1102,1102,925),(1055,1055,882)]

private theorem kept : (spans.all fun k => Interval.check ⟨k.1,k.2.1,[k.2.2]⟩ program.body) = true := by by_reduction

/-- The lines up to the atomic maximum are entered from the branch over them alone. -/
private theorem armed : Interval.check ⟨1056,1093,[]⟩ program.body = true := by by_reduction

variable {ℓ : KLaunch} {t : Thread ℓ} {rs : List (StepOut Loc)}

/-- The output lies below `2^64`, being allocated. -/
theorem Host.output_lt (h : Host ℓ) : output ℓ + N ℓ ≤ 2^64 := by
  have pos := h.some_
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (h.room (output ℓ,N ℓ) (.head _) (N ℓ - 1) (by dsimp only; omega))
  obtain ⟨k,A,hA,-,hi,-⟩ := allocLoc_byte hl
  have := h.admits.2.2.2.2.1 A (List.mem_of_getElem? hA)
  dsimp only at hi
  omega

/-- At each of the six lines, the address it writes from and, for a copy, the size, in any state of a thread.
The atomic maximum is reached only where the host passes `amax`. -/
private structure Aims (ℓ : KLaunch) (t : Thread ℓ) (s : State) : Prop where
  out0 : s.pc = 300 → s.regs 248 = some (output ℓ + 16384 * t.1 + 0) ∧ s.regs 250 = some 4096
  out1 : s.pc = 552 → s.regs 460 = some (output ℓ + 16384 * t.1 + 4096) ∧ s.regs 463 = some 4096
  out2 : s.pc = 807 → s.regs 675 = some (output ℓ + 16384 * t.1 + 8192) ∧ s.regs 677 = some 4096
  out3 : s.pc = 1049 → s.regs 878 = some (output ℓ + 16384 * t.1 + 12288) ∧ s.regs 881 = some 4096
  peak : s.pc = 1093 → s.regs 918 = some (amax ℓ) ∧ amax ℓ ≠ 0
  inv : s.pc = 1102 → s.regs 925 = some (scaleInv ℓ)

private theorem aims (h : Host ℓ) {x : Trace ((ℓ.prog program).env t) rs} (start : x.st 0 = ((ℓ.prog program).env t).start)
    (inputs : ∀ i r z, rs[i]? = some r → Valid ((ℓ.prog program).env t) (x.st i) r z →
      Warp.ParamOk (Warp.paramVal program ℓ) ((ℓ.prog program).env t) (x.st i) r) {j : Nat} (le : j ≤ rs.length) : Aims ℓ t (x.st j) := by
  have cert (a b d : Nat) (mem : (a,b,d) ∈ spans) : Interval.check ⟨a,b,[d]⟩ ((ℓ.prog program).env t).code = true :=
    List.all_eq_true.mp kept _ mem
  have r0 : ∀ j ≤ rs.length, (x.st j).pc = 12 → (x.st j).regs 0 = some t.1.val := fun j le pc => by
    rw [Interval.initial x (cert 0 12 0 (by decide)) start rfl le (by omega)]
    refine ((ℓ.kenv program t.1 t.2).initial 0).trans ?_
    rw [sregs]
    exact congrArg some (Nat.mod_eq_of_lt (by
      change t.1.val < ℓ.grid.1; have := t.1.isLt; have := h.blocks; have := h.grid; rw [this]; dsimp only; omega))
  have arg {q d : Nat} (i : Nat) (c : (i+1,q,d) ∈ spans) (slot : Warp.slotAt 262144 program 8 1 (262144 * (i+1)) = true)
      (site : program.body[i]? = some (none,.ld .weak (.sp .param) 8 [d] (.imm (262144 * (i+1))))) : x.Keeps i q d (ℓ.args.getD i 0) :=
    .param start rfl h.admits all_names inputs (cert _ _ _ c) site slot (by
      rw [show 262144 * (i+1) / 262144 - 1 = i by omega,show 262144 * (i+1) % 262144 = 0 by omega,pow_zero,Nat.div_one]
      exact Nat.mod_eq_of_lt (arg_lt h i))
  have r3 : x.Keeps 1 296 3 (output ℓ) := arg 1 (by decide) (by by_reduction) (by by_reduction)
  have r4 : x.Keeps 2 1092 4 (amax ℓ) := arg 2 (by decide) (by by_reduction) (by by_reduction)
  have r5 : x.Keeps 3 1101 5 (scaleInv ℓ) := arg 3 (by decide) (by by_reduction) (by by_reduction)
  have u := h.cta_lt t
  have room := h.cta t
  have top := h.output_lt
  have add (a b : Nat) (lt : a + b < 2^64) : (AluOp.add 64).apply [a,b] = a + b := Nat.mod_eq_of_lt lt
  have imm {p d n : Nat} (m : (p+1,p+1,d) ∈ spans)
      (site : program.body[p]? = some (none,.alu .mov d [.imm n])) : x.Keeps p (p+1) d n :=
    .alu start rfl (cert _ _ _ m) site (vs := [n]) (fun _ _ _ => rfl) rfl
  have r12 : x.Keeps 12 13 12 t.1 := .alu start rfl (cert 13 13 12 (by decide)) (o := .mov) (args := [.reg 0]) (vs := [t.1.val])
    (by by_reduction) (fun k le pc => by simp [r0 k le pc]) rfl
  have r13 : x.Keeps 13 296 13 (t.1 * 16384) := .alu start rfl (cert 14 296 13 (by decide)) (o := .mulWide 32 false)
    (args := [.reg 12,.imm 16384]) (vs := [t.1.val,16384]) (by by_reduction)
    (fun k le pc => by simp [r12 k le (by omega) (by omega)]) (by
      simp only [AluOp.apply,product,ofInt,Bool.false_eq_true,ite_false]
      rw [Nat.mod_eq_of_lt (show t.1.val < 2^32 by omega),show 16384 % 2^32 = 16384 from rfl]; omega)
  have out0 : x.Keeps 296 1045 248 (output ℓ + 16384 * t.1) := .alu start rfl (cert 297 1045 248 (by decide)) (o := .add 64)
    (args := [.reg 3,.reg 13]) (vs := [output ℓ,t.1 * 16384]) (by by_reduction)
    (fun k le pc => by simp [r3 k le (by omega) (by omega),r13 k le (by omega) (by omega)])
    (by rw [add _ _ (by omega),Nat.mul_comm])
  have next {p q d c : Nat} (hp : 296 < p ∧ p ≤ 1045) (hc : c < 16384) (m : (p+1,q,d) ∈ spans)
      (site : program.body[p]? = some (none,.alu (.add 64) d [.reg 248,.imm c])) : x.Keeps p q d (output ℓ + 16384 * t.1 + c) :=
    .alu start rfl (cert _ _ _ m) site (vs := [output ℓ + 16384 * t.1,c]) (fun k le pc => by simp [out0 k le (by omega) (by omega)])
      (add _ _ (by omega))
  have test : x.Keeps 1054 1055 882 ((AluOp.setp .eq 64 false).apply [amax ℓ,0]) := .alu start rfl (cert 1055 1055 882 (by decide))
    (args := [.reg 4,.imm 0]) (vs := [amax ℓ,0]) (by by_reduction)
    (fun k le pc => by simp [r4 k le (by omega) (by omega)]) rfl
  have pass {a b p c d n : Nat} (k : x.Keeps a b c n) (at_ : a < p ∧ p ≤ b) (m : (p+1,p+1,d) ∈ spans)
      (site : program.body[p]? = some (none,.alu .mov d [.reg c])) : x.Keeps p (p+1) d n :=
    .alu start rfl (cert _ _ _ m) site (vs := [n]) (fun j le pc => by simp [k j le (by omega) (by omega)]) rfl
  have at_ {p q d n : Nat} (k : x.Keeps p q d n) (lo : p < q) (pc : (x.st j).pc = q) : (x.st j).regs d = some n :=
    k j le (by omega) pc.le
  have copy {p q d c w : Nat} (hp : 296 < p ∧ p ≤ 1045 ∧ p < q ∧ c < 16384) (a : (p+1,q,d) ∈ spans)
      (b : (q-1+1,q-1+1,w) ∈ spans)
      (add_ : program.body[p]? = some (none,.alu (.add 64) d [.reg 248,.imm c]))
      (mov_ : program.body[q-1]? = some (none,.alu .mov w [.imm 4096])) (pc : (x.st j).pc = q) :
      (x.st j).regs d = some (output ℓ + 16384 * t.1 + c) ∧ (x.st j).regs w = some 4096 :=
    ⟨at_ (next (by omega) (by omega) a add_) (by omega) pc,imm b mov_ j le (by omega) (by omega)⟩
  refine ⟨fun pc => ⟨out0 j le (by omega) (by omega),at_ (imm (p := 299) (by decide) (by by_reduction)) (by omega) pc⟩,
    copy (p := 548) (by omega) (by decide) (by decide) (by by_reduction) (by by_reduction),
    copy (p := 804) (by omega) (by decide) (by decide) (by by_reduction) (by by_reduction),
    copy (p := 1045) (by omega) (by decide) (by decide) (by by_reduction) (by by_reduction),
    fun pc => ⟨at_ (pass r4 (p := 1092) (by omega) (by decide) (by by_reduction)) (by omega) pc,fun zero => ?_⟩,
    at_ (pass r5 (p := 1101) (by omega) (by decide) (by by_reduction)) (by omega)⟩
  obtain ⟨k,lt,site,inside,-⟩ := Interval.source x (p := 1055) (q := 1093) (ds := []) armed (by rw [start]; rfl) le (by omega) (by omega)
  have go := (x.jump start (dest := 1094) (d := 882) (by by_reduction) site (test k (by omega) (by omega) (by omega)) (by omega)).1
  rw [zero,show (AluOp.setp .eq 64 false).apply [0,0] = 1 from rfl,ite_eq_right (by decide)] at go
  rw [go] at inside
  exact absurd inside.2 (by decide)

variable {issued : Thread ℓ → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- What is known of the records issued, their threads' runs or more: states they pass through, in which every load of a
parameter reads its argument. -/
structure Tracked (ℓ : KLaunch) (issued : Thread ℓ → List (StepOut Loc)) where
  x : ∀ t, Trace ((ℓ.prog program).env t) (issued t)
  start : ∀ t, (x t).st 0 = ((ℓ.prog program).env t).start
  inputs : ∀ t i r z, (issued t)[i]? = some r → Valid ((ℓ.prog program).env t) ((x t).st i) r z →
    Warp.ParamOk (Warp.paramVal program ℓ) ((ℓ.prog program).env t) ((x t).st i) r

/-- **Every write of an allocation's byte, past a failure too, is to a buffer the kernel is to write.** -/
theorem issued_writes (h : Host ℓ) (tracked : Tracked ℓ issued) (part : (ℓ.prog program).ExecutesUpTo issued G) {e : E}
    (wr : G.Writes e) (real : ¬G.IsInit e) {l : Loc}
    (hl : G.In e l) (heap : ∃ k b, l = .heap k b) : ∃ p ∈ written ℓ, ∃ j < p.2, ℓ.allocLoc 1 (p.1 + j) = some l := by
  obtain ⟨name,-,-,hn,-⟩ := part
  obtain ⟨t,i,r,-,row,hit⟩ := Touch.write hn wr hl real
  let x := tracked.x t
  have le := (List.getElem?_eq_some_iff.mp row).1.le
  have A := aims h (x := x) (tracked.start t) (tracked.inputs t) le
  obtain ⟨g,c,line,-,took⟩ := hit.issued (x.step row)
  obtain ⟨k,b,rfl⟩ := heap
  have site := List.all_eq_true.mp sinks _ (List.mk_mem_zipIdx_iff_getElem?.2 line)
  simp only [hit.heap took,Bool.false_or] at site
  have low {a w R : Nat} (hr : (x.st i).regs R = some a) (lt : a < 2^w) :
      (x.st i).val ((ℓ.prog program).env t) (.disp R w 0) = some a := by
    have : (a : Int) < 2^w := by exact_mod_cast lt
    simp [TState.val,hr,ofInt,Int.emod_eq_of_lt (Int.natCast_nonneg a) this]
  have room := h.cta t
  have top := h.output_lt
  have copy {p a q d m : Nat} (pc : (x.st i).pc = p) (text : program.body[p]? = some (none,.cpBulk (.sp .global) (.sp .shared)
      (.disp a 64 0) (.disp q 32 0) (.bytes (.reg d)) none none false))
      (regs : (x.st i).regs a = some (output ℓ + 16384 * t.1 + m) ∧ (x.st i).regs d = some 4096) (hm : m ≤ 12288) :
      ∃ p ∈ written ℓ, ∃ j < p.2, ℓ.allocLoc 1 (p.1 + j) = some (.heap k b) := by
    rw [pc] at line
    cases line.symm.trans text
    obtain ⟨j,lt,loc⟩ := hit.drain took (low regs.1 (by omega)) regs.2
    rw [Host.locate_global] at loc
    exact ⟨_,.head _,16384 * t.1 + m + j,by dsimp only; omega,by rw [← loc]; congr 1; dsimp only; omega⟩
  simp only [List.contains_eq_mem,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at site
  rcases site with pc|pc|pc|pc|pc|pc
  · exact copy (q := 249) pc (by by_reduction) (A.out0 pc) (by omega)
  · exact copy (q := 462) pc (by by_reduction) (A.out1 pc) (by omega)
  · exact copy (q := 676) pc (by by_reduction) (A.out2 pc) (by omega)
  · exact copy (q := 880) pc (by by_reduction) (A.out3 pc) (by omega)
  · obtain ⟨aim,some_⟩ := A.peak pc
    have aim := low (w := 64) aim (arg_lt h 2)
    rw [pc] at line
    cases line.symm.trans (show program.body[1093]? = some (none,.atom (.strong (.relaxed,.relaxed) .gpu) (.sp .global) 4
      (.alu (.max 32 true)) 919 (.disp 918 64 0) [.reg 905]) by by_reduction)
    obtain ⟨j,lt,loc⟩ := hit.atom took aim
    rw [Host.locate_global] at loc
    exact ⟨(amax ℓ,4),by simp [written,float?,some_],j,lt,loc⟩
  · have aim := low (w := 64) (A.inv pc) (arg_lt h 3)
    rw [pc] at line
    cases line.symm.trans (show program.body[1102]? = some (none,.st .weak (.sp .global) 4 (.disp 925 64 0)
      [.reg 924]) by by_reduction)
    obtain ⟨u,hu,j,lt,loc⟩ := hit.store took aim
    rw [Host.locate_global] at loc
    simp only [List.length_singleton,Nat.lt_one_iff] at hu
    subst hu
    exact ⟨(scaleInv ℓ,4),by simp [written],j,lt,by simpa using loc⟩

/-- The number at `noop`, by its bytes. -/
theorem Host.asked_bytes (h : Host ℓ) (pass : noop ℓ ≠ 0) : asked ℓ < 2^32 ∧
    ∀ j < 4, ∀ l, ℓ.allocLoc 1 (noop ℓ + j) = some l → ℓ.init program l = .num (asked ℓ / 256^j % 256) := by
  have byte : ∀ j < 4, ∃ l, ℓ.allocLoc 1 (noop ℓ + j) = some l ∧ ∃ x < 256, ℓ.init program l = .num x := by
    intro j lt
    obtain ⟨l,hl,held⟩ := Option.any_eq_true .. |>.mp (h.flag (noop ℓ,4) (by simp [float?,pass]) j lt)
    refine ⟨l,hl,?_⟩
    obtain ⟨k,A,hA,-,-,rfl⟩ := allocLoc_byte hl
    simp only [KLaunch.init,Loc.init,hA,Option.bind_some] at held ⊢
    cases hx : A.init (noop ℓ + j - A.base) with
    | none => simp [hx] at held
    | some x => exact ⟨x.val,x.isLt,by simp⟩
  have nums : ∀ v ∈ (List.range 4).map (fun j => ℓ.init program (gl ℓ (noop ℓ + j))), ∃ x < 256, v = .num x := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨l,hl,x,hx⟩ := byte j (List.mem_range.mp hj)
    exact ⟨x,hx.1,by rw [gl,hl]; exact hx.2⟩
  refine ⟨(bytesNum_lt nums).trans_eq (by simp),fun j lt l hl => ?_⟩
  exact bytesNum_byte nums j _ (by simp [lt,gl,hl])

/-- **Every load of `noop` reads the number the host put there**, whatever other threads issue past a failure. -/
theorem flag_read (h : Host ℓ) (pass : noop ℓ ≠ 0) (tracked : Tracked ℓ issued) (part : (ℓ.prog program).ExecutesUpTo issued G)
    (ad : G.Admitted) {t : Thread ℓ} {i : Nat} {fp : List Loc} {v : Val} {e : E}
    (he : G.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret v⟩))
    (at_ : ((ℓ.prog program).env t).bytes (.sp .global) 4 4 (noop ℓ) = some fp) : ∃ n, v = .num n ∧ n % 2^32 = asked ℓ := by
  obtain ⟨rfl,all⟩ := Host.bytes_global at_
  obtain ⟨small,init⟩ := h.asked_bytes pass
  have byte {j : Nat} {l : Loc} (hj : ((List.range 4).map fun j => gl ℓ (noop ℓ + j))[j]? = some l) :
      j < 4 ∧ ℓ.allocLoc 1 (noop ℓ + j) = some l := by
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.length_map,List.length_range] at lt
    exact ⟨lt,by simpa using all j lt⟩
  obtain ⟨n,rfl,hn⟩ := load_of_inits part ad he (a := asked ℓ) (fun j l hj => init j (byte hj).1 l (byte hj).2) (fun w l hrf => by
    by_contra real
    obtain ⟨wr,-,hw,hr⟩ := ad.wf.rf_wf w l e hrf
    simp only [Exec.In,Exec.fp,he,Ev.fp] at hr
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨lt,hl⟩ := byte hj
    obtain ⟨k,A,-,-,-,eq⟩ := allocLoc_byte hl
    obtain ⟨p,hp,j',lt',hp'⟩ := issued_writes h tracked part wr real hw ⟨_,_,eq⟩
    have same := Front.allocLoc_inj hl hp'
    have := h.clear p hp (noop ℓ,4) (by simp [float?,pass])
    unfold Apart at this
    dsimp only at this
    omega)
  rw [List.length_map,List.length_range] at hn
  exact ⟨n,rfl,hn.trans (Nat.mod_eq_of_lt small)⟩

end Lachesis.Cast
