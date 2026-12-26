import Proofs.Kit.Warp.Inputs

/-!
# Decoding parameter loads in a fixed-stride argument layout

`slots` compares the model's entire aligned footprint with the expected bytes, including every
vector element. A successful check identifies the exact bits loaded in every lane.
-/

namespace Lachesis.Warp

open Lachesis.Front

private def slotBytes (p : Var) (off k : Nat) : List Loc :=
  (List.range k).map fun b => .byte p.name none (off + b)

def slots (stride : Nat) (d : KDecoded) : Bool :=
  d.body.all fun (_, i) =>
    match i with
    | .ld _ (.sp .param) k ds (.imm x) =>
      k != 0 && (d.V.locate 0 0 .param (k * ds.length) x).isSome &&
      (d.params[x / stride - 1]?).any fun p =>
        ((List.range ds.length).mapM fun j => (List.range k).mapM fun b =>
          d.V.locate 0 0 .param 1 (x + j * k + b)) ==
          some ((List.range ds.length).map fun j => slotBytes p (x % stride + j * k) k)
    | .ld _ (.sp .param) .. => false
    | _ => true

variable {d : KDecoded} {ℓ : KLaunch} {stride x k pc : Nat} {g : Guard Reg} {sem : Strength Rd} {ds : List Reg}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}

/-- A checked parameter load has an immediate address. -/
theorem slots_immediate (h : slots stride d) {a : Src Reg}
    (hc : d.body[pc]? = some (g, .ld sem (.sp .param) k ds a)) : ∃ x, a = .imm x := by
  unfold slots at h
  have hi := List.all_eq_true.mp h _ (List.mem_of_getElem? hc)
  cases a <;> first | exact ⟨_, rfl⟩ | contradiction

private theorem param_at (d : KDecoded) (dyn al n : Nat) :
    (d.vars dyn).locate 0 0 .param al n = d.V.locate 0 0 .param al n := by
  unfold Vars.locate
  simp only [KDecoded.vars]
  congr 1
  induction d.V.vars with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons]
    split
    · next h => simp [h.1, ih]
    · by_cases hp : v.space = .param <;> simp [hp, ih]

private theorem slot_eq (h : slots stride d) (hc : d.body[pc]? = some (g, .ld sem (.sp .param) k ds (.imm x))) :
    k ≠ 0 ∧ (d.V.locate 0 0 .param (k * ds.length) x).isSome ∧
    ∃ p, d.params[x / stride - 1]? = some p ∧
      ((List.range ds.length).mapM fun j => (List.range k).mapM fun b =>
        d.V.locate 0 0 .param 1 (x + j * k + b)) =
        some ((List.range ds.length).map fun j => slotBytes p (x % stride + j * k) k) := by
  unfold slots at h
  have hi := List.all_eq_true.1 h _ (List.mem_of_getElem? hc)
  cases hp : d.params[x / stride - 1]? <;> simp [hp, and_assoc] at hi ⊢
  exact hi

theorem slot_footprint (h : slots stride d)
    (hc : d.body[pc]? = some (g, .ld sem (.sp .param) k ds (.imm x))) :
    (((ℓ.prog d).env t).elems (.sp .param) k ds.length x).isSome := by
  obtain ⟨_, hal, _, _, hm⟩ := slot_eq h hc
  simp [Env.elems, env_locate_param, param_at, hal, hm]

private theorem param_find {ps : List Var} {xs : List Nat} {i : Nat} {v : Var}
    (hn : (ps.map (·.name)).Nodup) (hlen : xs.length = ps.length) (hv : ps[i]? = some v) :
    (ps.zip xs).find? (·.1.name == v.name) = some (v, xs.getD i 0) := by
  induction ps generalizing i xs with
  | nil => simp at hv
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    cases i with
    | zero => simp at hv; subst p; simp [List.getD]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hv
      have hne : p.name ≠ v.name := fun he => hn.1 (List.mem_map.2 ⟨v, List.mem_of_getElem? hv, he.symm⟩)
      simp [hne, ih hn.2 hlen hv, List.getD]

private theorem slot_val (ha : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    {i : Nat} {v : Var} (hv : d.params[i]? = some v) (off : Nat) :
    ∀ k, bytesNum ((slotBytes v off k).map (ℓ.init d)) = ℓ.args.getD i 0 / 256 ^ off % 256 ^ k := by
  have hp : (d.params.map (·.name)).Nodup := hn.sublist ((List.filter_sublist).map _)
  have he := param_find hp ha.args hv
  intro k
  induction k generalizing off with
  | zero => simp [slotBytes, bytesNum, Nat.mod_one]
  | succ k ih =>
    have hv' : ℓ.init d (.byte v.name none off) = .num (ℓ.args.getD i 0 / 256 ^ off % 256) := by
      simp [KLaunch.init, Loc.init, he, bits, pow_mul]
    rw [show slotBytes v off (k + 1) = .byte v.name none off :: slotBytes v (off + 1) k by
      simp [slotBytes, List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]]
    simp only [List.map_cons, bytesNum, hv', Val.toNat, ih]
    rw [pow_succ' 256 k, Nat.mod_mul, pow_succ, Nat.div_div_eq_div_mul]

theorem slot_value (h : slots stride d) (ha : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    (hc : d.body[pc]? = some (g, .ld sem (.sp .param) k ds (.imm x))) {j : Nat} (hj : j < ds.length) :
    paramVal d ℓ k x j = ℓ.args.getD (x / stride - 1) 0 / 256 ^ (x % stride + j * k) % 256 ^ k := by
  obtain ⟨-, -, p, hp, hm⟩ := slot_eq h hc
  have hj' := mapM_getElem hm j
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.bind_some] at hj'
  simp only [paramVal, paramLoc, param_at, ← hj', Option.getD_some, slot_val ha hn hp]

/-- The register value of each element of a parameter load. -/
theorem slot_load (h : slots stride d) (ha : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    {s s' : TState Reg} {r : StepOut Loc} {told : Told} {pick : Pick}
    (hP : ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) s r)
    (hc : d.body[s.pc]? = some (g, .ld sem (.sp .param) k ds (.imm x)))
    (hs : Instr.step ((ℓ.prog d).env t) s told pick (.ld sem (.sp .param) k ds (.imm x)) = some (r, s')) {j : Nat} (hj : j < ds.length) :
    (told.own j).loaded k (pick.num j) = ℓ.args.getD (x / stride - 1) 0 / 256 ^ (x % stride + j * k) % 256 ^ k := by
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨_, -, ls, hls, rfl, -⟩ := hs
  have hl := elems_length hls
  obtain ⟨x', y, hx, hv, he⟩ := hP _ _ _ _ _ hc (slot_eq h hc).1 j (told.own j)
    ⟨ls[j]'(by omega), sem, by simp⟩
  obtain rfl : x = x' := Option.some.inj hx
  rw [hv]
  exact he.trans (slot_value h ha hn hc hj)

end Lachesis.Warp
