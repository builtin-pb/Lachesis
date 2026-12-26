import Kernels.GemmFp4.Direct
import Proofs.Kit.Matrix.Cells

/-! # Where an allocation places the cells of the two blocks -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (State Can Took)
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {s : State} {o : Nat}

/-- The CTA of rank `q` of a thread's pair, as the thread's `tcgen05` operations name its places. -/
noncomputable def side (t : Thread ℓ) (q : Nat) : Side Loc :=
  ⟨fun a => (((ℓ.prog text.program).env t).mapa a q).map (.cluster,·),if q = rank t then some else (pairOf ℓ.clusters t.1).peer⟩

set_option maxRecDepth 100000 in
theorem grouped : text.program.paired = true := by by_reduction

namespace Contract
variable (h : Contract ℓ text.program)
include h

theorem rank_window (t : Thread ℓ) :
    ((ℓ.prog text.program).env t).rank ((ℓ.prog text.program).env t).window = some (rank t) := by
  rw [h.window, Env.rank, show List.range 32 = 0 :: 1 :: (List.range 30).map (· + 2) by decide]
  have r := rank_lt t
  change List.find? (fun q => mapaOf (PTX.vol ℓ.cluster) _ q == some _) _ = _
  rw [h.volume]
  rcases (show rank t = 0 ∨ rank t = 1 by omega) with e | e <;> rw [e] <;> rfl

/-- Both CTAs are named, with the even one first. -/
theorem sides (t : Thread ℓ) : ((ℓ.prog text.program).env t).sides = some [side t 0,side t 1] := by
  have r := rank_lt t
  have pa : ((ℓ.prog text.program).env t).pair = some (pairOf ℓ.clusters t.1) := ite_eq_left (e := none) grouped
  rw [Env.sides,pa]
  simp only [h.rank_window,Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.map_cons,List.map_nil,
    side,Lachesis.route,Env.side,pa,Option.isSome_some,Option.getD_some,ite_true]
  rcases (show rank t = 0 ∨ rank t = 1 by omega) with e | e <;> rw [e] <;> rfl

theorem side_sh {q : Nat} (hq : q < 2) (ho : o < 228352) : (side t q).sh (place (rank t) o) = some (.cluster,place q o) := by
  change (((ℓ.prog text.program).env t).mapa _ q).map _ = _
  rw [h.mapa (rank_lt t) hq ho]; rfl

theorem side_tm {q : Nat} (hq : q < 2) :
    ∀ r k, (side t q).tm (.cell t.1 r k) = some (.cell (2 * pair t + q) r k) := by
  have r := rank_lt t
  have own := own_eq t
  by_cases e : q = rank t
  · subst e; simp [side,own]
  have peer : peerCta ℓ.clusters t.1 = some (2 * pair t + q) := by
    rw [peerCta,h.rank_eq t,show rank t ^^^ 1 = q by
      rcases (show rank t = 0 ∧ q = 1 ∨ rank t = 1 ∧ q = 0 by omega) with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> rfl,
      ite_eq_left (by rw [h.volume]; exact hq),h.cta_eq]
  simp [side,e,pairOf,peer]


end Contract

private theorem can_grant {e : Env Reg Loc} {a : Nat} {la : Loc} {ss : List (Side Loc)}
    {ld cs : List Loc} (ha : e.alloc = some la)
    (placed : e.bytes (.sp .shared) 4 4 a = some ld)
    (sides : e.sides = some ss) (span : e.span 0 tmemLanes (unitCols * 16) = some cs)
    (mapped : ∀ c ∈ ss, ∀ l ∈ cs, (c.tm l).isSome) : Can e s (.alloc (.imm a) (.imm 512)) := by
  have all : (ss.mapM fun c : Side Loc => cs.mapM c.tm).isSome :=
    mapM_isSome fun c hc => mapM_isSome (mapped c hc)
  obtain ⟨ls,ok⟩ := Option.isSome_iff_exists.mp all
  apply GemmFp4.issued
  simp only [Instr.step,TState.val,show nUnits 512 = some 16 by rfl,ha,placed,sides,
    Option.bind_eq_bind,Option.bind_some,tcStep]
  by_cases lead : e.leads = true
  · rw [ite_eq_left lead]
    by_cases odd : (e.side == 1) = true
    · simp only [odd,ite_true,Option.pure_def,Option.bind_some,meetStep,Instr.mask,TState.val,
        Option.bind_eq_bind,show full % 2^32 = full by rfl,full_names,guard,Option.isSome_some]
    have fit : ((Cond.room 16).eval (.num 0) = some true → Val.fits 0 16 (.num 0)) := by intro h; cases h
    simp only [ite_eq_right odd,Told.all,Pick.all,guard,ite_eq_left fit,ite_true,Nat.mul_zero,span,ok,Option.pure_def,Option.bind_some]
    simp only [meetStep,Instr.mask,TState.val,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      show full % 2^32 = full by rfl,full_names,guard,ite_true,Option.isSome_some]
  · rw [ite_eq_right lead]
    simp only [meetStep,Instr.mask,TState.val,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      show full % 2^32 = full by rfl,full_names,guard,ite_true,Option.isSome_some]

theorem Contract.grant (h : Contract ℓ text.program) :
    Can ((ℓ.prog text.program).env t) s (.alloc (.imm (place (rank t) hand)) (.imm 512)) := by
  refine can_grant (cs := rectangle t.1 0 128 512) (ss := [side t 0,side t 1]) (la := if text.program.paired then .alloc (evenCta ℓ.clusters t.1) 2 else .alloc t.1 1)
    rfl (h.stretch .own (by decide) (by decide) (by decide) (by decide)) (h.sides t)
    (locate_span ℓ text.program t.1 t.2 (m := 128) (n := 512) (a := 0) (by decide) (by decide)) ?_
  intro c hc l hl
  obtain ⟨r,_,j,_,rfl⟩ := mem_rectangle.mp hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · rw [h.side_tm (q := 0) (by decide)]; rfl
  · rw [h.side_tm (q := 1) (by decide)]; rfl

end Lachesis.GemmFp4
