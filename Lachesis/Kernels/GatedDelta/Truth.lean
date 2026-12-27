import Kernels.GatedDelta.TruthGranted
import Kernels.GatedDelta.TruthReads
import Kernels.GatedDelta.TruthRight

/-! # What every thread is told is right

The host's words are read as they were given, the lanes of a warp agree on what they read, the allocation answers zero, and each copy reads its map whole. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t : Thread k} {i : Nat}

/-- A load of the allocation's answer gives zero. -/
theorem answer_at (hi : i < (H.runs t).length) (past : H.Past t (i + 1)) (well : H.Well t i) {q x : Nat} {a : Src Nat} (hp : (H.st t i).pc = q) (hl : line q = (none, .ld .weak (.sp .shared) 4 [x] a))
    (ha : (H.st t i).val (env k d t) a = some 1584) : (H.st t (i + 1)).regs x = some 0 := by
  have T := H.st_tape t
  have hr := List.getElem?_eq_getElem (l := H.runs t) hi
  have hcd := T.fetch H.setup hr
  rw [hp, hl] at hcd
  have he : (env k d t).elems (.sp .shared) 4 1 1584 = some [handle t.1] := by
    rw [Env.elems_one, show 1584 = adr 560 from rfl, H.setup.handleBytes t]; rfl
  rcases T.next hr with hv | hn
  · obtain ⟨u, z, hst⟩ := Flow.took (by rw [hp]; exact hcd) rfl hv
    simp only [Instr.step, loadStep, ha, List.length_singleton, he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨h4, h5⟩ := hst
    obtain ⟨e, he⟩ := past i (Nat.lt_succ_self i) i le_rfl (p := 0) (q := 0) (z := .acc ⟨handle t.1, .read .weak .ret (u.own 0)⟩) (by rw [own_at hr, ← h4]; rfl)
    rw [← h5]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    simp only [TState.set, TState.adv, ite_true]
    rw [granted he fun j hj r hr hm => well j hj r hr (by obtain ⟨_, _, _, hx⟩ := hm; rw [(H.offer hr hx).2.2.1]; rfl)]
  · exfalso
    have can : Can (env k d t) (H.st t i) (.ld .weak (.sp .shared) 4 [x] a) := by
      refine ⟨.all, .all, ?_⟩
      simp only [Instr.step, loadStep, ha, List.length_singleton, he, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact ⟨_, _, rfl⟩
    obtain ⟨_, _, hz⟩ := can.valid (by rw [hp]; exact hcd) rfl
    exact hn.noStep.2 _ _ hz

theorem answers (hi : i < (H.runs t).length) (past : H.Past t (i + 1)) (well : H.Well t i) (hp : (H.st t i).pc ∈ [367, 2148, 3896, 4608]) : ∀ x ∈ Instr.dsts (line (H.st t i).pc).2, (H.st t (i + 1)).regs x = some 0 := by
  have K1 := (H.known_warp hi.le (past.mono (Nat.le_succ i))).pick 95 (c' := 1024) rfl rfl .nil
  have K2 := K1.alu hi.le 2137 (x := 2304) rfl (by decide +kernel) rfl (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  intro x hx
  rcases hp with hp | hp | hp | hp <;> rw [hp] at hx
  · obtain rfl : x = _ := List.mem_singleton.1 hx
    exact answer_at hi past well hp rfl (by simp only [TState.val, K1.get le_rfl hp 95 rfl (by decide +kernel)]; rfl)
  · obtain rfl : x = _ := List.mem_singleton.1 hx
    exact answer_at hi past well hp rfl (by simp only [TState.val, K2.get le_rfl hp 2304 rfl (by decide +kernel)]; rfl)
  · obtain rfl : x = _ := List.mem_singleton.1 hx
    exact answer_at hi past well hp rfl (by simp only [TState.val, K1.get le_rfl hp 95 rfl (by decide +kernel)]; rfl)
  · obtain rfl : x = _ := List.mem_singleton.1 hx
    exact answer_at hi past well hp rfl (by simp only [TState.val, K2.get le_rfl hp 2304 rfl (by decide +kernel)]; rfl)

theorem reads (H : History k d) : H.Reads where
  info {t t'} hc hw {i i'} hi hi' p p' g hp hl w w' x hx _ := by
    by_cases hq : (H.st t i).pc ∈ [367, 2148, 3896, 4608]
    · rw [answers hi p w hq x hx, answers hi' p' w' (hp ▸ hq) x (hp ▸ hx)]
    · refine H.read_info hi hi' p p' g hp ?_ x hx
      simp only [infoLoads, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hl hq ⊢
      tauto
  counts {_ _} _ _ {_ _} hi hi' p p' g hp hl := H.read_counts hi hi' p p' g hp hl
  handle {_ _ _ _ _} he well := granted he well
  boxes {t i r j x o} hr here _ ho hs g hg := History.boxes (H := H) (t := t) (i := i) (r := r) (j := j) (x := x) (o := o) hr here ho hs g hg

end History

/-- **Every assumption of a fair path holds.** -/
theorem FairPaths.checked (P : FairPaths k d) (H : History k d) : P.toPaths.Checked H := P.checked_of H.reads

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.History.inputs
#print axioms Lachesis.GatedDelta.FairPaths.checked
