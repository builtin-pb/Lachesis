import Proofs.Snapshot.Fp4Gemm.Beats

/-! # Where a thread handles a strip -/
namespace Lachesis.Fp4
open Front Static Project Flow

/-- The lines that need the turn's step: the load of a strip and its store. No leg but the epilogue's strips has them. -/
def Legs.strips (r : Role) (g : Legs) : Bool :=
  ([g.head,g.before,g.after,g.last,g.tail] ++ if r.w < 4 then [] else [g.more,g.early,g.final]).all fun l =>
    l.log.all fun a => a.pc != 734 && a.pc != 830

set_option maxRecDepth 100000 in
theorem Role.Ok.strips {r : Role} (ok : r.Ok) : r.legs.strips r = true := by
  by_roles ok

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

theorem strip_at (h : Host ℓ) {c : Slot} (hc : c ∈ tape t win) (line : c.spot.pc = 734 ∨ c.spot.pc = 830) :
    t.2.val < 128 ∧ stepAt (role t true) ℓ c.spot < 8 := by
  have none' := (Host.kind_role t win).strips
  simp only [Legs.strips,List.all_eq_true,Bool.and_eq_true,bne_iff_ne] at none'
  obtain ⟨l,_,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
  simp only [Entry.slot,(S.one a.pc).1] at line
  have out (mem : l ∈ [(role t win).legs.head,(role t win).legs.before,(role t win).legs.after,(role t win).legs.last,(role t win).legs.tail] ++
      if (role t win).w < 4 then [] else [(role t win).legs.more,(role t win).legs.early,(role t win).legs.final]) : False := by
    have := none' l mem a ha; omega
  have low : (role t win).w < 4 := by
    by_contra no
    refine out ?_
    cases S <;> simp [no]
  refine ⟨?_,?_⟩
  · have : kind t < 4 := low
    have := h.threads; have := t.2.isLt
    unfold kind at *; split_ifs at * <;> omega
  have eight : (role t win).bodies ℓ = 8 := ite_eq_left low
  cases S with
  | early _ hk | more _ hk | final _ hk => exact eight ▸ hk
  | _ => exact (out (by simp)).elim

end Lachesis.Fp4
