import Kernels.GemmFp4.RingAccess
/-! # The cells read by a strip load -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
open Flow (Took State)
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {ℓ : KLaunch} {t s' : Thread ℓ} {i k m n q j : Nat} {s z : State} {r : StepOut Loc}
  {win : Bool} {p : Spot}

theorem made_strip (line : p.pc = 734) (made : Made t win p) :
    kind t < 4 ∧ p.i < turns ℓ (pair t) ∧ p.k < 8 ∧ p = ⟨1,p.i,1,p.k,734⟩ := by
  have alone := Role.Ok.each (P := fun r => r.inHead 734 = false ∧ r.inOpening 734 = false ∧
    r.inClosing 734 = false ∧ r.inTail 734 = false ∧ ∀ b, r.inStep b 734 ↔ r.w < 4)
    (by decide +kernel) (Contract.kind_role t win)
  obtain ⟨a,b,c,d,e⟩ := alone
  rw [made_iff (by rw [line];decide),line] at made
  simp only [a,b,c,d,e,Bool.false_eq_true,and_false,or_false,false_or] at made
  obtain ⟨i,hi,k,hk,eq,low⟩ := made
  rw [show (role t win).bodies ℓ = 8 from ite_eq_left low] at hk
  rw [eq]; exact ⟨low,hi,hk,rfl⟩

private theorem set_zip {ds vs : List Nat} (nd : ds.Nodup) {j d v : Nat} (hd : ds[j]? = some d)
    (hv : vs[j]? = some v) (s : State) :
    ((ds.zip vs).foldl (fun u a => u.set a.1 a.2) s).regs d = some v := by
  induction ds generalizing j vs s with
  | nil => simp at hd
  | cons a ds ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp nd
    cases vs with
    | nil => simp at hv
    | cons b vs =>
      cases j with
      | zero =>
        cases hd; cases hv
        simp only [List.zip_cons_cons,List.foldl_cons]
        rw [foldl_set_regs Prod.fst Prod.snd away (fun a ha => (List.of_mem_zip ha).1),set_regs,ite_eq_left rfl]
      | succ j => exact ih nd hd hv _

/-- The register and the unit event at the same index of a strip load. -/
theorem strip_shape {i k : Nat} (hk : k < 8) (low : t.2.val < 128)
    (run : Took ((ℓ.prog text.program).env t) s (.tcLd .s32x32b false (List.range' 684 32) (.imm (2097152 * (t.2.val / 32) + 208 * (i % 2) + 32 * k)) 0 0) r z) :
    ∃ told : Told, r.own[0]? = some [.issue .tcLd] ∧ r.unit =
      [((List.range 32).map fun j => Loc.cell t.1 t.2.val (208 * (i % 2) + 32 * k+j)).zipIdx.map fun (l, j) =>
        ⟨[l],.read .weak (.feed .tmem) (told.unit 0 j)⟩] ∧
      (r.fails = false → ∀ j < 32, ∃ n, z.regs (684+j) = some n ∧ Loaded 4 (told.unit 0 j) n) := by
  let b := 208 * (i % 2) + 32 * k
  let a := 2097152 * (t.2.val / 32) + 208 * (i % 2) + 32 * k
  have end' : b + 32 ≤ 512 := by unfold b;omega
  have address : (a+0) % 2^32 = 2^16 * (32 * (t.2.val / 32 % 4)) + b := by
    rw [Nat.mod_eq_of_lt (show t.2.val / 32 < 4 by omega)]
    unfold a b; omega
  obtain ⟨told,pick,step⟩ := run
  obtain ⟨v,v_eq,cs,hcs,issue⟩ := tcLdStep_cases step
  have ev : a = v := Option.some.inj v_eq
  rw [← ev,address,List.length_range'] at hcs
  have placed : ((ℓ.prog text.program).env t).tcCells .s32x32b false 32
      (2^16 * (32 * (t.2.val / 32 % 4)) + b) 0 =
      some ((List.range 32).map fun j => Loc.cell t.1 t.2.val (b+j)) := by
    have := locate_lane ℓ text.program t.1 t.2 0 end'
    rw [Nat.mod_eq_of_lt low] at this; exact this
  obtain rfl := Option.some.inj (placed.symm.trans hcs)
  rcases tcIssue_cases issue with ⟨_,rfl,rfl⟩ | ⟨_,rfl,_⟩
  · refine ⟨told,rfl,rfl,fun _ j hj => ⟨_,?_,Val.loads 4 _ (pick.num j)⟩⟩
    simp only [TState.adv,List.length_map,List.length_range]
    have pk : ∀ xs : List Nat, tcPack false xs = xs := by intro xs; cases xs <;> rfl
    rw [pk]
    exact set_zip List.nodup_range' (j := j) (by simp [hj]) (by simp [hj]) _
  exact ⟨told,rfl,rfl,by simp [StepOut.fails]⟩

/-- All 32 words of the row at a load, with their actual values. -/
theorem strip_units {i k : Nat} (hk : k < 8) (low : t.2.val < 128)
    (run : Took ((ℓ.prog text.program).env t) s (.tcLd .s32x32b false (List.range' 684 32) (.imm (2097152 * (t.2.val / 32) + 208 * (i % 2) + 32 * k)) 0 0) r z) :
    r.own[0]? = some [.issue .tcLd] ∧ r.unit.length = 1 ∧ ∀ u ∈ r.unit, ∀ x ∈ u, ∃ v b, x = ⟨[.cell t.1 t.2.val b],.read .weak (.feed .tmem) v⟩ ∧
      208 * (i % 2) + 32 * k ≤ b ∧ b < 208 * (i % 2) + 32 * k + 32 := by
  obtain ⟨_,own,unit,_⟩ := strip_shape hk low run
  rw [unit]
  refine ⟨own,rfl,fun u hu x hx => ?_⟩
  obtain rfl := List.mem_singleton.mp hu
  obtain ⟨⟨l,c⟩,mem,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx mem)
  have := List.mem_range.mp hj
  exact ⟨_,_,rfl,by omega,by omega⟩

end Lachesis.GemmFp4
