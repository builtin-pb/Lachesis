import Kernels.GemmFp4.Space
import Kernels.GemmFp4.Read

/-! # Shared-memory and barrier instructions with no replies used by the walk -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (Term Valuation State Took Can)
set_option maxHeartbeats 150000
set_option maxRecDepth 10000

/-- The instructions below can issue for every register state with their operands.
Their replies need no hypothesis about the memory execution. -/
def direct {R : Type} : Instr R → Bool
  | .mbInit .. | .arrive .. | .waitLoop _ _ _ _ _ _ [] _ _ _ | .commit ..
  | .mma .. | .tcCp .. => true
  | .prefetchMap .. | .st .. | .fence .. | .exit | .groupCommit .. | .asyncWait .. | .createPolicy .. => true
  | _ => false

theorem issued {L : Type} {e : Env Reg L} {s : State} {j : Instr Reg}
    (some : (Instr.step e s .all (.all 0) j).isSome = true) : Can e s j := by
  obtain ⟨⟨r,z⟩,eq⟩ := Option.isSome_iff_exists.mp some
  exact ⟨.all,.all 0,r,z,eq⟩

variable {ℓ : KLaunch} {t : Thread ℓ} {s : State} {o : Nat}

theorem bindOk {α β : Type} {x : Option α} {f : α → Option β}
    (hx : x.isSome) (hf : ∀ y, (f y).isSome) : (x.bind f).isSome := by
  obtain ⟨v,rfl⟩ := Option.isSome_iff_exists.mp hx
  exact hf v

private theorem starts {e : Env Reg Loc} {a n : Nat} {l : List Loc}
    (room : e.mbar (.sp .shared) a = some l) (hn : (mbCount (n % 2^32)).isSome) :
    Can e s (.mbInit (.imm a) (.imm n)) := by
  obtain ⟨c,eq⟩ := Option.isSome_iff_exists.mp hn
  apply issued
  simp only [Instr.step,TState.val,room,eq,Option.bind_eq_bind,Option.bind_some]
  rfl

private theorem posts {e : Env Reg Loc} {a d x : Nat} {l : List Loc} {sp : Win} {q : Strength (Rd × Wr)}
    (room : e.mbar sp a = some l) :
    Can e s (.arrive q sp d (.imm a) (.imm 1) (.imm x)) := by
  apply issued
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,room]
  rfl

private theorem waits {e : Env Reg Loc} {a : Nat} {l : List Loc} {q : Rd} {sc : Scope} {d b u : Nat}
    (room : e.mbar (.sp .shared) a = some l) :
    Can e s (.waitLoop q sc d (.imm a) .parity (.imm b) [] d false (some (.imm u))) := by
  have out (n : Nat) : Guard.eval e (s.set d n) (some (d,false)) = some (n == 0) := by
    cases n <;> simp [Guard.eval,TState.val,TState.set]
  apply issued
  have hint : (some (.imm u)).mapM (s.val e) = some (some u) := rfl
  have pos : Exits e d false (s.set d 1) = true := by rw [Exits,out]; rfl
  have neg : Exits e d false (s.set d 0) = false := by rw [Exits,out]; rfl
  simp only [Instr.step,TState.val,room,hint,iter,runBody,Option.bind_eq_bind,Option.bind_some,
    Option.any_some,pos,neg, Bool.not_false, Bool.and_self, guard, ite_true, Option.pure_def]
  rfl

private theorem commits {e : Env Reg Loc} {x : Nat}
    (room : ∀ z ∈ e.dests .cluster (some 3), ((z.2 x).bind (e.mbar z.1)).isSome) :
    Can e s (.commit (.imm x) (some (.imm 3))) := by
  have hm : (some (.imm 3)).mapM (s.val e) = some (some 3) := rfl
  have some' : e.dests .cluster (some 3) ≠ [] := by
    rw [Env.dests, Ne, List.map_eq_nil_iff]; decide
  apply issued
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,hm,guard,if_pos some']
  change (Option.bind (List.mapM _ _) _).isSome
  refine bindOk ?_ (fun _ => rfl)
  refine mapM_isSome fun z hz => ?_
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (room z.1 (List.fst_mem_of_mem_zipIdx hz))
  obtain ⟨v,hv,hl⟩ := Option.bind_eq_some_iff.mp hl
  simp [hv,hl]

private theorem stores {e : Env Reg Loc} {a : Nat} {xs : List (Src Nat)}
    {ns : List Nat} (elem : (e.elems (.sp .shared) 4 xs.length a).isSome)
    (src : xs.mapM (s.val e) = some ns) : Can e s (.st .weak (.sp .shared) 4 (.imm a) xs) := by
  obtain ⟨_,elem⟩ := Option.isSome_iff_exists.mp elem
  apply issued
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,elem,src]
  rfl

private theorem creates {e : Env Reg Loc} {d : Nat} (valid : e.policy 0) :
    Can e s (.createPolicy d (.imm 1065353216)) := by
  have ok : (Float.f32.ex false 1065353216).cmp (.num false 0 1 0) = some .gt ∧
      (Float.f32.ex false 1065353216).cmp (.num false 1 1 0) ≠ some .gt := by decide +kernel
  apply issued
  have allowed : e.policy ((Pick.all 0).num 0 % 2^64) = true := valid
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left ok,allowed,ite_true,Option.pure_def]
  rfl

private theorem prefetch {e : Env Reg Loc} {a : Nat} (placed : (e.tmap a).isSome) :
    Can e s (.prefetchMap (.imm a)) := by
  apply issued
  simp [Instr.step,TState.val,guard,placed]

namespace Contract
variable (h : Contract ℓ text.program)
include h

theorem init_can (hi : o + 8 ≤ 228352) (al : o % 8 = 0)
    {n : Nat} (hn : (mbCount (n % 2^32)).isSome) :
    Can ((ℓ.prog text.program).env t) s (.mbInit (.imm (place (rank t) o)) (.imm n)) :=
  starts (h.mbar .own hi al) hn

theorem arrive_can {sp : Win} {r v : Nat} (n : Names t sp r v) (hi : o + 8 ≤ 228352)
    (al : o % 8 = 0) {q : Strength (Rd × Wr)} {d x : Nat} :
    Can ((ℓ.prog text.program).env t) s (.arrive q sp d (.imm (place r o)) (.imm 1) (.imm x)) :=
  posts (h.mbar n hi al)

theorem wait_can (hi : o + 8 ≤ 228352) (al : o % 8 = 0) {q : Rd} {sc : Scope} {d b : Nat} :
    Can ((ℓ.prog text.program).env t) s (wait q sc d (place (rank t) o) b) :=
  waits (u := 10000000) (h.mbar .own hi al)

theorem commit_can (hi : o + 8 ≤ 228352) (al : o % 8 = 0) :
    Can ((ℓ.prog text.program).env t) s (.commit (.imm (place (rank t) o)) (some (.imm 3))) := by
  refine commits fun z hz => ?_
  have := List.mem_map_of_mem (f := fun d : Win × (Nat → Option Nat) => (d.1,d.2 (place (rank t) o))) hz
  rw [h.both (rank_lt t) (by omega)] at this
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at this
  rcases this with ⟨w,g⟩ | ⟨w,g⟩ <;> rw [w,g,Option.bind_some,h.mbar (.pair _ (by decide)) hi al] <;> rfl

theorem keep_can {i j : Nat} (hi : i < 4) (hj : j < 4) {xs : List Nat} (four : xs.length = 4) {x : Nat → Nat} :
    Can ((ℓ.prog text.program).env t) s (keep (rank t) t.2.val i j xs x) := by
  have tid := t.2.isLt; have := h.threads
  have small : j ^^^ (t.2.val / 2 % 4) < 4 := Nat.xor_lt_two_pow (n := 2) hj (Nat.mod_lt _ (by decide))
  let off := stagedAt i + 64 * t.2.val + 16 * (j ^^^ (t.2.val / 2 % 4))
  have elem := h.elems (t := t) (o := off) (w := 4) (m := 4) .own (by decide)
    (by unfold off stagedAt; omega) (by decide) (by unfold off stagedAt; omega)
  have src : (xs.map fun d => Src.imm (R := Nat) (x d)).mapM (s.val ((ℓ.prog text.program).env t)) = some (xs.map x) := by
    rw [List.mapM_map]
    exact mapM_some fun _ _ => rfl
  refine stores ?_ src
  rw [List.length_map,four]
  rw [elem]; rfl

omit h in
theorem create_can {d : Nat} : Can ((ℓ.prog text.program).env t) s (.createPolicy d (.imm 1065353216)) := by
  apply creates
  rfl

theorem prefetch_can {a : Nat} (mem : a ∈ [4398047297536,4398047821824,4398048346112,4398048870400,4398049394688]) :
    Can ((ℓ.prog text.program).env t) s (.prefetchMap (.imm a)) := by
  have ok : (((ℓ.prog text.program).env t).tmap a).isSome := by
    change (ℓ.maps.lookup a).isSome
    have params : ([2,4,6,8,10].map (param text.program)) =
        [4398047297536,4398047821824,4398048346112,4398048870400,4398049394688] := by by_reduction
    rw [← params] at mem
    obtain ⟨_,a,b,c,d,e⟩ := h.maps
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp only [a,b,c,d,e] <;> rfl
  exact prefetch ok

end Contract
end Lachesis.GemmFp4
