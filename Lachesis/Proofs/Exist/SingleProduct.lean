import Proofs.Exist.SingleLine

/-!
# Replaying Tensor Memory copies and products

Each unit takes its operand values at its turn. For a paired product
this includes both CTAs' contributions to B.
-/

namespace Lachesis.Exist.Single

variable {R L : Type} [DecidableEq R] [DecidableEq L] {d : L → Space} {M : Mem L}
  {fail : Nat} {env : Env R L} {s z : TState R} {r : StepOut L}

set_option maxHeartbeats 850000 in
theorem product {k dst o a aT b i ms sc en told pick}
    (h : Instr.step env s told pick (.mma k dst o a aT b i ms sc en) = some (r,z)) :
    ∃ told, Accepted d M fail s (Instr.step env s told pick (.mma k dst o a aT b i ms sc en)) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨x,hx,ss,hss,_,ok,f,hf,_,hu,_⟩ := h
  apply retell (told := told)
  simp only [Instr.step,hx,hss,ok,hf,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  refine units id (by simp [List.nodup_range]) (fun v w x (e : v x = w x) => by simp only [e]) nofun ⟨rfl,rfl⟩ hu ?_
  · intro j _ bs hb N
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨rs,hr,_,hj,ds,hd,_⟩ := hb
    obtain ⟨v,hv⟩ := held d N fun j => ((rs[j]?).map (·.1)).getD []
    refine ⟨fun _ => v,?_⟩
    simp only [hr,hj,hd,Option.bind_some,Option.some.injEq,exists_eq_left']
    generalize (List.foldr _ 0 _ : Nat) = w
    let inputs : List (Access L Nat .unit) :=
      rs.zipIdx.map fun ((fp,op),j) => ⟨fp,.read .weak (.feed op) (v j)⟩
    have sorted : ∀ a ∈ inputs, Real.tier a = 0 := by
      intro a ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      rfl
    let output : List (Access L Nat .unit) := if ds.isEmpty then [] else [⟨ds,.write .weak w⟩]
    have sorted' : ∀ a ∈ output, Real.tier a = 2 := by
      unfold output
      split <;> simp [Real.tier]
    have good (rd : Nat → Val) : Scan d N (inputs.map (effect rd)) := by
      apply reads
      intro e he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      obtain ⟨⟨p,j⟩,hp,rfl⟩ := List.mem_map.mp hq
      have := hv j
      rw [List.mem_zipIdx_iff_getElem?.1 hp] at this
      exact ⟨okRead this rfl rfl,rfl⟩
    change Scan d N (unitSteps (inputs ++ output))
    rw [grouped sorted sorted' (.inr rfl),List.map_append]
    apply (good _).append
    unfold output
    split
    · trivial
    · exact ⟨okWrite rfl rfl,trivial⟩

set_option maxHeartbeats 450000 in
theorem tcCp {sh dd o sd told pick}
    (h : Instr.step env s told pick (.tcCp sh dd o sd) = some (r,z)) :
    ∃ told, Accepted d M fail s (Instr.step env s told pick (.tcCp sh dd o sd)) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨_,ha,_,hd,_,hc,_,hg,_,hside,_,hu,_⟩ := h
  apply retell (told := told)
  simp only [Instr.step,ha,hd,hc,hg,hside,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  refine units Prod.snd (by simpa using List.nodup_range') (fun v w x e => by simp only [e]) nofun ⟨rfl,rfl⟩ hu ?_
  · rintro side _ bs hb N
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨ls,hs,_,he,_,hm,_⟩ := hb
    obtain ⟨v,hv⟩ := Mem.read_exists d N ls
    refine ⟨fun _ _ => v,?_⟩
    simp only [hs,he,hm,Option.bind_some,Option.some.injEq,exists_eq_left']
    exact ⟨okRead hv rfl rfl,okWrite rfl rfl,trivial⟩

end Lachesis.Exist.Single
