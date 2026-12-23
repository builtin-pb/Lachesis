import Proofs.Exist.SingleLine

/-!
# Replaying Tensor Memory copies and products

Each unit takes its operand values at its turn. For a paired product
this includes both CTAs' contributions to B. The result words satisfy
the instruction's guard for these new inputs, including when the
accumulator comes from a read.
-/

namespace Lachesis.Exist.Single

variable {R L : Type} [DecidableEq R] [DecidableEq L] {d : L → Space} {M : Mem L}
  {fail : Nat} {env : Env R L} {s z : TState R} {r : StepOut L}

set_option maxHeartbeats 850000 in
theorem product {k dst o a aT b i ms sc en cs}
    (h : Instr.step env s (.mma k dst o a aT b i ms sc en) cs = some (r,z)) :
    ∃ choice, Accepted d M fail s (Instr.step env s (.mma k dst o a aT b i ms sc en) choice) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def] at h
  obtain ⟨x,hx,ss,hss,_,⟨ok,hlen⟩,f,hf,_,hu,_⟩ := h
  have len : cs.length = (List.range ss.length).length := by simpa using hlen
  obtain ⟨cs',us',hl,hu',hs⟩ := destinations (d := d) (M := M) len hu (choose := by
    rintro j _ ⟨_,_⟩ bs hb N
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨rs,hr,_,hj,ds,hd,_⟩ := hb
    obtain ⟨vs,hv,_,hread⟩ := series (xs := rs)
      (P := fun p v => Mem.Read d N p.1 v) (Q := fun _ => True) (fun p _ => by
        obtain ⟨v,hv⟩ := Mem.read_exists d N p.1
        exact ⟨v,hv,trivial⟩)
    let ws := (x.outs f vs ss.length j).map (·.getD 0)
    have hg := (Option.guard_eq_some' (p := vs.length = rs.length ∧
      ws.length = (x.outs f vs ss.length j).length ∧
      ∀ p ∈ (x.outs f vs ss.length j).zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) ()).mpr
      ⟨hv,List.length_map _,Mma.words hf vs ss.length j⟩
    refine ⟨(vs,ws),?_⟩
    simp only [hr,hj,hd,hg,Option.bind_some,Option.some.injEq,exists_eq_left']
    let inputs : List (Access L Nat .unit) :=
      (rs.zip vs).map fun ((fp,op),v) => ⟨fp,.read .weak (.feed op) v⟩
    have sorted : ∀ a ∈ inputs, Real.tier a = 0 := by
      intro a ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      rfl
    let output : List (Access L Nat .unit) :=
      if ds.isEmpty then [] else [⟨ds,.write .weak (ws.foldr (fun w n => w + 2 ^ 32 * n) 0)⟩]
    have sorted' : ∀ a ∈ output, Real.tier a = 2 := by
      unfold output
      split <;> simp [Real.tier]
    have good (rd : Nat → Val) : Scan d N (inputs.map (effect rd)) := by
      apply reads
      intro e he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact ⟨okRead (hread p hp) rfl rfl,rfl⟩
    change Scan d N (unitSteps (inputs ++ output))
    rw [grouped sorted sorted' (.inr rfl),List.map_append]
    apply (good _).append
    unfold output
    split
    · trivial
    · exact ⟨okWrite rfl rfl,trivial⟩)
  have hg := (Option.guard_eq_some' (p := x.ok ss.length ∧ cs'.length = ss.length) ()).mpr
    ⟨ok,by simpa using hl⟩
  refine ⟨cs',?_⟩
  simp only [Instr.step,hx,hss,hg,hf,hu',Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
  exact ⟨issues hs,rfl,rfl,by simp⟩

set_option maxHeartbeats 450000 in
theorem tcCp {sh dd o sd vs}
    (h : Instr.step env s (.tcCp sh dd o sd) vs = some (r,z)) :
    ∃ q, Accepted d M fail s (Instr.step env s (.tcCp sh dd o sd) q) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.guard_eq_some',Option.pure_def] at h
  obtain ⟨_,ha,_,hd,_,hc,_,hside,_,hlen,_,hu,_⟩ := h
  obtain ⟨vs,us,hl,hu',hs⟩ := destinations (d := d) (M := M) hlen.1 hu (choose := by
    rintro side _ _ bs hb N
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨ls,hs,_,he,_,hm,_⟩ := hb
    obtain ⟨v,hv⟩ := Mem.read_exists d N ls
    refine ⟨v,?_⟩
    simp only [hs,he,hm,Option.bind_some,Option.some.injEq,exists_eq_left']
    exact ⟨okRead hv rfl rfl,okWrite rfl rfl,trivial⟩)
  have hg := (Option.guard_eq_some' ()).mpr (And.intro hl hlen.2)
  refine ⟨vs,?_⟩
  simp only [Instr.step,ha,hd,hc,hside,hg,hu',Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
  exact ⟨issues hs,rfl,rfl,by simp⟩

end Lachesis.Exist.Single
