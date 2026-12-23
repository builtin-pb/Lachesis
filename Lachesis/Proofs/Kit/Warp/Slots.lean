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

/-- A single vector access at an evaluated parameter address. This
also covers register-relative addresses in an otherwise dynamic program. -/
def slotAt (stride : Nat) (d : KDecoded) (k n x : Nat) : Bool :=
  k != 0 && (d.V.locate 0 0 .param (k * n) x).isSome &&
  (d.params[x / stride - 1]?).any fun p =>
    ((List.range n).mapM fun j => (List.range k).mapM fun b =>
      d.V.locate 0 0 .param 1 (x + j * k + b)) ==
      some ((List.range n).map fun j => slotBytes p (x % stride + j * k) k)

def slots (stride : Nat) (d : KDecoded) : Bool :=
  d.body.all fun (_, i) =>
    match i with
    | .ld _ (.sp .param) k ds (.imm x) => slotAt stride d k ds.length x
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

private theorem slot_eq {n : Nat} (h : slotAt stride d k n x) :
    k ≠ 0 ∧ (d.V.locate 0 0 .param (k * n) x).isSome ∧
    ∃ p, d.params[x / stride - 1]? = some p ∧
      ((List.range n).mapM fun j => (List.range k).mapM fun b =>
        d.V.locate 0 0 .param 1 (x + j * k + b)) =
        some ((List.range n).map fun j => slotBytes p (x % stride + j * k) k) := by
  cases hp : d.params[x / stride - 1]? <;> simp [slotAt,hp,and_assoc] at h ⊢
  exact h

theorem slotAt.footprint {n : Nat} (h : slotAt stride d k n x) :
    (((ℓ.prog d).env t).elems (.sp .param) k n x).isSome := by
  obtain ⟨_, hal, _, _, hm⟩ := slot_eq h
  simp [Env.elems, env_locate_param, param_at, hal, hm]

theorem slots.at_line (h : slots stride d)
    (hc : d.body[pc]? = some (g, .ld sem (.sp .param) k ds (.imm x))) :
    slotAt stride d k ds.length x :=
  List.all_eq_true.mp h _ (List.mem_of_getElem? hc)

theorem slot_footprint (h : slots stride d)
    (hc : d.body[pc]? = some (g, .ld sem (.sp .param) k ds (.imm x))) :
    (((ℓ.prog d).env t).elems (.sp .param) k ds.length x).isSome := by
  exact slotAt.footprint (slots.at_line h hc)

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
  have he := param_find hp ha.2.2.1 hv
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

theorem slotAt.value {n : Nat} (h : slotAt stride d k n x) (ha : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    {j : Nat} (hj : j < n) :
    paramVal d ℓ k x j = ℓ.args.getD (x / stride - 1) 0 / 256 ^ (x % stride + j * k) % 256 ^ k := by
  obtain ⟨-, -, p, hp, hm⟩ := slot_eq h
  have hj' := mapM_getElem hm j
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.bind_some] at hj'
  simp only [paramVal, paramLoc, param_at, ← hj', Option.getD_some, slot_val ha hn hp]

theorem slot_value (h : slots stride d) (ha : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    (hc : d.body[pc]? = some (g, .ld sem (.sp .param) k ds (.imm x))) {j : Nat} (hj : j < ds.length) :
    paramVal d ℓ k x j = ℓ.args.getD (x / stride - 1) 0 / 256 ^ (x % stride + j * k) % 256 ^ k :=
  slotAt.value (slots.at_line h hc) ha hn hj

/-- The register value of each element of a parameter load. -/
theorem slotAt.load {arg : Src Reg} (h : slotAt stride d k ds.length x) (ha : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    {s s' : TState Reg} {r : StepOut Loc} {cs : List (Val × Nat)}
    (hP : ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) s r)
    (hc : d.body[s.pc]? = some (g, .ld sem (.sp .param) k ds arg))
    (addr : s.val ((ℓ.prog d).env t) arg = some x)
    (hs : Instr.step ((ℓ.prog d).env t) s (.ld sem (.sp .param) k ds arg) cs = some (r, s')) :
    cs.length = ds.length ∧ ∀ j z, cs[j]? = some z →
      z.2 = ℓ.args.getD (x / stride - 1) 0 / 256 ^ (x % stride + j * k) % 256 ^ k := by
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨_, -, ls, hls, _, hg, rfl, -⟩ := hs
  obtain ⟨hlen, hload⟩ := (Option.guard_eq_some' _).1 hg
  have hl := elems_length hls
  refine ⟨hlen, ?_⟩
  intro j z hz
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  obtain ⟨x', y, hx, hv, he⟩ := hP _ _ _ _ _ hc (slot_eq h).1 j cs[j].1
    ⟨ls[j]'(by omega), sem, by simp; exact ⟨cs[j].2, List.getElem?_zip_eq_some.2
      ⟨List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj⟩⟩⟩
  obtain rfl : x = x' := Option.some.inj (addr.symm.trans hx)
  have hv' := hload _ (List.getElem_mem hj)
  rw [hv] at hv'
  exact hv'.trans (he.trans (slotAt.value h ha hn (by omega)))

/-- The register value of each element of a parameter load. -/
theorem slot_load (h : slots stride d) (ha : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    {s s' : TState Reg} {r : StepOut Loc} {cs : List (Val × Nat)}
    (hP : ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) s r)
    (hc : d.body[s.pc]? = some (g, .ld sem (.sp .param) k ds (.imm x)))
    (hs : Instr.step ((ℓ.prog d).env t) s (.ld sem (.sp .param) k ds (.imm x)) cs = some (r, s')) :
    cs.length = ds.length ∧ ∀ j z, cs[j]? = some z →
      z.2 = ℓ.args.getD (x / stride - 1) 0 / 256 ^ (x % stride + j * k) % 256 ^ k :=
  slotAt.load (slots.at_line h hc) ha hn hP hc rfl hs

end Lachesis.Warp
