import Kernels.FA4SplitContext.CorrLowCheck
import Kernels.FA4SplitContext.SoftSignals

/-! # A low non-matrix operation is either a query or an arrival
outside the two words consumed by the epilogue. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {v : Pick} {u : Told} {pc addr : Nat}
  {R : Type} {τ : Perf} {x : Access Location R τ}
  {dst src sig : Src Reg} {bs : List (List (Src Reg))}

def Meets (b : Access Location R τ) : Prop :=
  ∀ y o, o<272 → (some 1,Loc.byte "__dynamic_shmem__0" (some (y,none)) o) ∈ b.fp →
    b.op.reads → b.op.obj ∧ (b.op.writes → o<160 ∨ 176≤o)

structure Guarded (pc : Nat) (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → Meets b
  unit : Matrix.Gate.region pc=3 ∨ ∀ us ∈ r.unit, ∀ b ∈ us, Meets b

theorem Meets.high (h : ∀ l ∈ x.fp, Outside Low.keep l) : Meets x := by
  intro y o low hit
  exact (h _ hit y o (by
    by_contra bad
    have yes := Nat.ble_eq.mp (Bool.eq_true_of_not_eq_false bad)
    omega) rfl).elim

theorem Guarded.only (h : Only Low.keep r) : Guarded pc r :=
  ⟨fun st hs b hb => .high (h.own st hs b hb),
    .inr (fun us hu b hb => .high (h.unit us hu b hb))⟩

theorem Guarded.nil : Guarded pc ⟨[],[]⟩ := ⟨by simp,.inr (by simp)⟩

theorem Guarded.failed (h : Guarded pc r) : Guarded pc r.fail := by
  refine ⟨?_,h.unit⟩
  intro st hs b hb
  rcases List.mem_append.mp hs with good|bad
  · exact h.own _ good _ hb
  obtain rfl := List.mem_singleton.mp bad
  simp at hb

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

theorem side {fp : List Location}
    (ref : (S.prog.env t).mbar (.sp .shared) addr = some fp)
    (keep : other addr)
    {o y : Nat} (hit : (some 1,Loc.byte "__dynamic_shmem__0" (some (y,none)) o) ∈ fp) :
    o < 160 ∨ 176 ≤ o := by
  obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp ref
  obtain ⟨i,hi,h⟩ := mapM_mem mem _ hit
  obtain ⟨j,eq,place⟩ := window H ht (.inl rfl) h
  have le := List.mem_range.mp hi
  simp at place
  simp only [other,Bool.or_eq_true,Nat.ble_eq] at keep
  omega

set_option maxHeartbeats 1400000 in
theorem bulk
    (hm : s.val (S.prog.env t) sig = some addr) (sep : other addr)
    (h : Instr.step (S.prog.env t) s u v
      (.cpBulk (.sp .shared) (.sp .global) dst src (.tile bs) (some sig) none false) =
      some (r,z)) : Guarded pc r := by
  refine ⟨?_,.inr ?_⟩
  · intro st hst b he
    obtain ⟨⟨rest,own,hf⟩,_⟩ := cpBulk_own h
    rw [own] at hst
    rcases List.mem_cons.mp hst with rfl|hst
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp he
      cases bad
    rw [hf st hst,List.mem_singleton] at he
    cases he
  intro us hu x hx
  have glob {fp : List Location} {a} (read : (S.prog.env t).bytes (.sp .global) 128 128 a = some fp) :
      ∀ l ∈ fp, Outside Low.keep l := by
    intro l hit
    obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,loc⟩ := mapM_mem mem _ hit
    exact global_outside H loc
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨d,a,b,cm,lm,_,_,hb,hcm,hlm,_,step⟩ := bulk_unit h hi
  have at_ : b = some addr := by simpa [hm] using hb.symm
  subst b
  cases hcm
  rcases step with ⟨fp,rfl,rfl⟩|⟨w,ad,lb,ps,ls,ld,lf,hw,hp,hls,hld,hlf,_,bar,rfl⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact .high (glob (hlm _ rfl).1)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? hw))
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hx
  rcases hx with ((hx|rfl|rfl)|hx)|⟨_,rfl⟩
  · simp only [List.mem_map,Option.mem_toList] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    exact .high (glob (hlm _ rfl).1)
  · apply Meets.high
    intro l hl
    obtain ⟨_,_,loc⟩ := mapM_mem hls l hl
    exact global_outside H loc
  · intro _ _ _ _ rd; cases rd
  · simp only [Option.mem_toList,Option.map_eq_some_iff] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    obtain ⟨_,_,eq,read,he⟩ := bar fp rfl
    cases eq
    simp at he
    subst_vars
    intro _ _ _ hit _
    exact ⟨rfl,fun _ => side H ht read sep hit⟩
  intro _ _ _ _ rd; cases rd

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.bulk
