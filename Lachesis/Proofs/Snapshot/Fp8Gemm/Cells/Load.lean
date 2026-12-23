import Proofs.Snapshot.Fp8Gemm.Cells.Multiply
import Proofs.Snapshot.Fp8Gemm.Defined.Epilogue
import Proofs.Snapshot.Fp8Gemm.Visit
import Proofs.Snapshot.Fp8Gemm.Defined.Multiplies
import Proofs.Snapshot.Fp8Gemm.Iterations.Mma

/-! # Which accumulator each access of Tensor Memory touches

Visit `i` of the MMA warp multiplies into accumulator `i % 4` of both CTAs of its pair, and visit `i` of an epilogue
lane loads its own row of accumulator `i % 4` of its CTA. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Defined

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {t : Thread ℓ} {i k : Nat} {r : StepOut Loc}
local notation "X" => v.run t
local notation "Eₜ" => Prog.env (ℓ.prog program) t
local notation "U" => Fin.val (Prod.fst t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

section
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem turnKept : intact 853 1018 [715] program.body = true := by by_reduction
theorem turnEnds : intact 1018 1024 [] program.body = true := by by_reduction
end

/-- The MMA warp's accumulator at a line of visit `i`. -/
theorem cursor (role : View.assigned t .mma) (seen : Iterations.Present v t) (lead : R % 2 = 0) (at_ : v.Within t i k)
    (live : k ≤ (runs t).length) (pc : ((X).st k).pc < 1018) : ((X).st k).regs 715 = some (i % 4) := by
  rw [at_.keeps v (d := .mma) (q := 1018) (ds := [715]) role live turnKept turnEnds pc 715 List.mem_cons_self]
  exact (Iterations.Mma.current v role seen lead at_.bound (at_.lo.trans live)).2.2.2.2.2.2.2.2.1

/-- The cells of a strip of one lane's row. -/
def row (u tid i s : Nat) : List Loc := (List.range 32).map fun j => .cell u (tid % 128) (128*(i%4) + 32*s + j)

theorem load_record {e : Env Nat Loc} {s z : State} {ds : List Nat} {x addr : Nat} {ls : List Loc}
    (run : Took e s (.tcLd .s32x32b false ds (.reg x) 0 0) r z) (hx : s.regs x = some addr) (small : addr < 2^32)
    (cells : e.tcCells .s32x32b false ds.length addr 0 = some ls) :
    r.own[0]? = some [.issue .tcLd] ∧ (∀ (st j : Nat) (a : Access Loc Empty .thread), (r.own[st]?).bind (·[j]?) = some (Ev.acc a) → a.fp = [e.meet s.meets]) ∧
      ∃ vs, vs.length = ls.length ∧
      r.unit = [(ls.zip vs).map fun (l,y) => ⟨[l],.read .weak (.feed .tmem) y⟩] := by
  obtain ⟨⟨mt,cs⟩,step⟩ := run
  have at_ : tmemAt addr 0 0 = addr := by unfold tmemAt; omega
  simp only [Instr.step,TState.val,hx,Option.bind_eq_bind,Option.bind_some,at_,cells,Option.bind_eq_some_iff,
    Option.guard_eq_some'] at step
  obtain ⟨_,⟨len,_⟩,step⟩ := step
  unfold tcIssue at step
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨⟨r',s'⟩,met,rfl,_⟩ := step
  refine ⟨rfl,fun st j a at' => ?_,cs.map (·.1),by simpa using len,?_⟩
  · rcases meetStep_cases met with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> rcases st with _|_|_|st <;> rcases j with _|_|j <;>
      simp [syncEvs,meetEv] at at' <;> subst at' <;> rfl
  rw [List.zip_map_right,List.map_map]
  rfl

/-- What a load of strip `s` in visit `i` reads. -/
theorem loads (zero : Handle v) (all : Total (ℓ.prog program) runs v.name) (role : View.assigned t .output)
    (at_ : v.Within t i k) (row : (runs t)[k]? = some r) {b : Nat × Nat × Nat} (hb : b ∈ Output.strips)
    (pc : ((X).st k).pc = b.1) (real : Valid Eₜ ((X).st k) r ((X).st (k+1))) :
    r.own[0]? = some [.issue .tcLd] ∧ (∀ (st j : Nat) (a : Access Loc Empty .thread), (r.own[st]?).bind (·[j]?) = some (Ev.acc a) → a.fp = [(Eₜ).meet ((X).st k).meets]) ∧
      ∃ vs, vs.length = 32 ∧
      r.unit = [((Cells.row U t.2 i b.2.2).zip vs).map fun (l,y) => ⟨[l],.read .weak (.feed .tmem) y⟩] := by
  have live := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨ds,site,len⟩ := Output.ports b hb
  have aim := Output.aimed v zero all role at_.bound at_.lo at_.hi live.le hb pc
  have strip : b.2.2 < 4 := (by decide : ∀ b ∈ Output.strips, b.2.2 < 4) b hb
  have run := Flow.took (by rw [pc]; exact site) rfl real.fault real
  have cells : (Eₜ).tcCells .s32x32b false ds.length (Output.place (t.2.val/32) i b.2.2) 0 = some (Cells.row U t.2 i b.2.2) := by
    rw [len,show Output.place (t.2.val/32) i b.2.2 = 2^16*(32*(t.2.val/32%4)) + (128*(i%4) + 32*b.2.2) by
      unfold Output.place; omega]
    exact locate_lane ℓ program t.1 t.2 0 (by omega)
  obtain ⟨issue,own,vs,l,unit⟩ := load_record run aim (by unfold Output.place; omega) cells
  exact ⟨issue,own,vs,by simpa [Cells.row] using l,unit⟩

omit v in
/-- A multiply's descriptors are its registers. -/
theorem descriptors {e : Env Nat Loc} {s : State} {ra rb i en acc x y : Nat} {ms : List (Src Nat)} {on : Bool}
    (op : e.mmaOf s .f8f6f4 (.reg acc) 0 (.reg ra) none (.reg rb) (.reg i) ms none (.reg en) = some (Defined.Mma.product a x y on)) :
    s.regs ra = some x ∧ s.regs rb = some y := by
  simp only [Env.mmaOf,TState.val,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at op
  obtain ⟨xa,isA,_,_,_,_,_,_,_,_,yb,isB,_,_,_,_,eq⟩ := op
  obtain ⟨rfl,rfl⟩ : xa = x ∧ yb = y := ⟨congrArg Mma.a eq,congrArg Mma.b eq⟩
  exact ⟨isA,isB⟩

/-- What a multiply in visit `i` issues and does. -/
theorem multiplies (zero : Handle v) (role : View.assigned t .mma) (seen : Iterations.Present v t) (lead : R % 2 = 0)
    (at_ : v.Within t i k) (row : (runs t)[k]? = some r) (good : ∀ j < k, Ready Eₜ ((X).st j))
    (real : Valid Eₜ ((X).st k) r ((X).st (k+1))) {p a' b' f z e : Nat} (hf : (p,a',b',f,z,e) ∈ Defined.Mma.factors)
    (pc : ((X).st k).pc = p) :
    ∃ x y w ss, (((X).st k).regs e = some w ∧ Env.mmaOf Eₜ ((X).st k) .f8f6f4 (.reg 742) 0 (.reg a') none (.reg b') (.reg f) (List.replicate 8 (.reg z)) none (.reg e) =
        some (Defined.Mma.product (128*(i%4)) x y (w != 0))) ∧ (Eₜ).sides = some ss ∧
      r.own = [r.unit.map fun _ => .issue (.mma (128*(i%4)) (256,128))] ∧
      r.unit.length = 2 ∧ ∀ q us, r.unit[q]? = some us → q < 2 ∧
        MatrixUnit Eₜ (Defined.Mma.product (128*(i%4)) x y (w != 0)) ss q us := by
  have live := (List.getElem?_eq_some_iff.mp row).1
  have range : 916 ≤ p ∧ p ≤ 985 := (by decide : ∀ x ∈ Defined.Mma.factors, 916 ≤ x.1 ∧ x.1 ≤ 985) _ hf
  have flag : (((X).st k).regs e).isSome := by
    have ok := List.all_eq_true.mp Defined.Mma.sitesFormed _ hf
    simp only [Defined.Mma.formed,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨x,_,hx,_⟩ := matrix (Flow.took (by rw [pc]; exact ok.1.1.1.1.1) rfl real.fault real)
    cases eq : ((X).st k).regs e with
    | some _ => rfl
    | none => simp [Env.mmaOf,TState.val,eq] at hx
  obtain ⟨site,m,_,x,y,w,at680,_,_,at_e,op⟩ := Defined.Mma.operation v ((zero t k live.le).1 (by omega) (by omega)) live.le good hf pc flag
  obtain rfl : i%4 = m := by
    have := cursor v role seen lead at_ live.le (by omega)
    rw [at680] at this
    exact (Option.some.inj this).symm
  obtain ⟨x',ss,hx,hs,_,own,len,units⟩ := matrix (Flow.took (by rw [pc]; exact site) rfl real.fault real)
  cases op.symm.trans hx
  have two : ss.length = 2 := by
    obtain ⟨f,g,eq⟩ := Grant.sides h (t := t)
    cases hs.symm.trans eq
    rfl
  exact ⟨x,y,w,ss,⟨at_e,op⟩,hs,own,len.trans two,fun q us hq =>
    ⟨by have := (List.getElem?_eq_some_iff.mp hq).1; omega,units hq⟩⟩

end Lachesis.Gemm.Cells
