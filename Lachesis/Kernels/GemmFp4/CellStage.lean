import Kernels.GemmFp4.Take
import Kernels.GemmFp4.Boxes

/-! # The paired rectangle covered by a grant and the rectangle covered by a free -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 3200
set_option maxHeartbeats 3000000
variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {u i n k j : Nat} {x : Access Loc Empty .thread}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

def bothSides (p : Nat) : List Loc :=
  rectangle (2*p) 0 128 512 ++ rectangle (2*p+1) 0 128 512

theorem bothSides_mem {p : Nat} :
    Loc.cell u i n ∈ bothSides p ↔ u / 2 = p ∧ i < 128 ∧ n < 512 := by
  rw [bothSides,List.mem_append,cell_rectangle,cell_rectangle]
  omega

theorem mapped_pair (h : Contract ℓ text.program)
    {ss : List (Side Loc)} {lists : List (List Loc)} (hs : (Eₜ).sides = some ss)
    (cs : ss.mapM (fun c => ((Eₜ).span (unitCols * 0) tmemLanes (unitCols * 16)).bind fun row =>
      row.mapM c.tm) = some lists) :
    lists.flatten = bothSides (pair t) := by
  rw [h.sides] at hs
  cases hs
  have span : (Eₜ).span (unitCols * 0) tmemLanes (unitCols * 16) = some (rectangle t.1 0 128 512) :=
    locate_span ℓ text.program t.1 t.2 le_rfl (by decide)
  have cover (q : Nat) (small : q < 2) :
      (rectangle t.1 0 128 512).mapM (side t q).tm = some (rectangle (2 * pair t + q) 0 128 512) :=
    mapM_grid (a := fun r j => Loc.cell t.1 r (0+j)) (g := fun r j => Loc.cell (2*pair t+q) r (0+j))
      (fun r j _ _ => h.side_tm small r (0+j))
  simp only [List.mapM_cons,List.mapM_nil,span,Option.bind_eq_bind,Option.bind_some,cover 0 (by decide),
    cover 1 (by decide),Option.pure_def,Option.some.injEq] at cs
  subst lists
  rw [List.flatten_cons,List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

theorem grant_stage (h : Contract ℓ text.program) (zero : kind t = 0)
    (run : Took Eₜ s (callAt t grantAt (data s)) r z)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc x)) (mem : Loc.cell u i n ∈ x.fp) :
    t.2.val = 0 ∧ rank t = 0 ∧ k = 3 ∧ j = 0 := by
  obtain ⟨told,key,b,cs,late,_,_,_,eq⟩ := (take_record h zero run).2 (.inr ⟨_,_,_,hit⟩)
  rw [eq] at hit
  by_cases lead : t.2.val = 0
  swap
  · rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [lead,syncEvs,meetEv] at hit
    all_goals subst x; simp [env_meet] at mem
  by_cases odd : rank t = 1
  · rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;> simp [lead,odd,syncEvs,meetEv] at hit
    all_goals subst x; simp [env_meet,bytes,Dynamic.bytes] at mem
  have even : rank t = 0 := by have := rank_lt t; omega
  cases late <;> rcases k with _|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
    simp [lead,odd,syncEvs,meetEv] at hit
  all_goals subst x; simp [env_meet,bytes,Dynamic.bytes] at mem
  all_goals exact ⟨lead,even,rfl,rfl⟩

theorem free_stage (h : Contract ℓ text.program) (zero : kind t = 0) {pc : Nat} (line : pc = 875 ∨ pc = 888)
    (run : Took Eₜ s (callAt t (farewell t pc) (data s)) r z)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc x)) (mem : Loc.cell u i n ∈ x.fp) :
    t.2.val = 0 ∧ pc = 888 ∧ k = 2 ∧ j = 1 ∧
    ∃ w, x = ⟨rectangle t.1 0 128 512,.rmw .weak (.dealloc (rank t) 0 16) none w⟩ := by
  obtain ⟨told,key,y,v,blk,rest,last,_,eq⟩ := (leave_record h zero line run).2 (.inr ⟨_,_,_,hit⟩)
  rw [eq] at hit
  by_cases lead : t.2.val = 0
  swap
  · cases blk <;> rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [lead,syncEvs,meetEv] at hit
    all_goals subst x; simp [env_meet] at mem
  rcases last with rfl|⟨rfl,w,rfl⟩ <;> cases blk <;> rcases k with _|_|_|_|k <;> rcases j with _|_|_|j <;>
    simp [lead,syncEvs,meetEv] at hit
  all_goals subst x; simp [env_meet] at mem
  all_goals exact ⟨lead,rfl,rfl,rfl,_,rfl⟩

end Lachesis.GemmFp4
