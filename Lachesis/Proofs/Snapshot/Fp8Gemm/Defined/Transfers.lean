import Proofs.Snapshot.Fp8Gemm.Defined.Scales
import Proofs.Snapshot.Fp8Gemm.Defined.Small
import Proofs.Snapshot.Fp8Gemm.Defined.Outbound

/-! # Every tensor copy of the kernel has a step

The loader's boxes start at a multiple of the box along `K`; the epilogue's at one of the four strips of its tile,
whose coordinates are not negative because the tile is one of the output. -/
namespace Lachesis.Gemm.Defined
open Front Project Project.Defined Flow
open Lachesis.Flow (Term)

/-- The strips of a tile: the copy's line, the register of its column, the column in the tile. -/
def strips : List (Nat × Nat × Nat) := [(1495,1041,0),(1606,1370,32),(1717,1492,64),(1834,1618,96)]

def along (d : Nat) : Term := .binary (.shl 32) (.var d) (.lit 7)

set_option maxRecDepth 64000
section
set_option maxHeartbeats 20000000

theorem outs : strips.all (fun (p,d,s) => program.body[p]? == some (none,.cpBulk (.sp .global) (.sp .shared) (.reg 940)
      (.disp ([1250,1372,1494,1620].getD (s/32) 0) 32 0) (.tile [[.reg d,.reg 1040,.reg 235]]) none none false) &&
    resolve program.body [1852] p [193] 20 1040 == some (along 193) &&
    resolve program.body [1852] p [234] 20 d == some (if s = 0 then along 234 else .binary (.add 32) (along 234) (.lit s))) = true := by
  by_reduction

theorem copies : program.body.zipIdx.all (fun (l,p) => match l with
    | (none,.cpBulk .cluster (.sp .global) _ _ (.tile [[.reg d,_,_]]) (some _) _ true) =>
        p < 717 && (d == 369 || d == 428)
    | (_,.cpBulk ..) => (strips.map (·.1)).contains p
    | _ => true) = true := by by_reduction
end

theorem valued {A B : Type} {f : A → Option B} {xs : List A} (h : (xs.mapM f).isSome) {y : A} (hy : y ∈ xs) : (f y).isSome := by
  obtain ⟨vs,hv⟩ := Option.isSome_iff_exists.mp h
  clear h
  induction xs generalizing vs with
  | nil => cases hy
  | cons z zs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hv
    obtain ⟨v,hv,_,hw,_⟩ := hv
    rcases List.mem_cons.mp hy with rfl|mem
    · rw [hv]; rfl
    exact ih mem _ hw

theorem round {n : Nat} (h : n%128 = 0) : toInt 32 n % 16 = 0 := by unfold toInt; split <;> omega

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {k : Nat} {i : Instr Nat}
local notation "S" => Trace.st (v.run t) k
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable (live : k ≤ (runs t).length) (good : ∀ j < k, Ready ((ℓ.prog program).env t) ((v.run t).st j))
include live good

/-- **Where a strip's copy starts**: the strip's first column and the tile's first row, in elements. -/
theorem strip_corner (all : Total (ℓ.prog program) runs v.name) (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t .output) {n p d s : Nat}
    (at_ : v.Within t n k) {z : Nat × Nat} (tile : Tile.mine ℓ t.1 (Tile.site v t n).1 (Tile.site v t n).2 = z) (mem : (p,d,s) ∈ strips) (pc : (S).pc = p) :
    (S).regs d = some (128*z.2+s) ∧ (S).regs 1040 = some (128*z.1) ∧ (S).regs 235 = some 0 := by
  have code := List.all_eq_true.mp outs _ mem
  simp only [Bool.and_eq_true,beq_iff_eq] at code
  obtain ⟨⟨-,row⟩,column⟩ := code
  have band := (by decide : ∀ z ∈ strips, 1495 ≤ z.1 ∧ z.1 ≤ 1834 ∧ z.2.2 ≤ 96) _ mem
  dsimp only at band
  have held := Tile.holding (o := true) v all sch role at_.bound at_.lo at_.hi live (show _ < 1846 by omega)
  have small := Tile.small (o := true) v all sch role at_.bound (at_.lo.trans live)
  rw [tile] at held small
  have shl (d x : Nat) (small : x < 2^24) (ne : d ≠ windowVar) : (along d).eval (fun y => if y = windowVar then (Eₜ).window else x) = 128*x := by
    simp only [along,Term.eval,ite_eq_right ne]
    exact (Scale.shift (k := 7) (by decide) _ (by decide) (by omega)).trans (Nat.mul_comm _ _)
  rw [← pc] at row column
  refine ⟨?_,?_,Tile.flat (o := true) v all sch role at_.bound at_.lo at_.hi live (show _ < 1851 by omega)⟩
  · rw [Scale.value v live good (fun _ => z.2) column (by decide) (fun r mem => by cases List.mem_singleton.mp mem; exact held.1)]
    split
    · subst s; rw [shl 234 z.2 small.2 (by decide)]; rfl
    simp only [Term.eval,shl 234 z.2 small.2 (by decide)]
    change some ((128*z.2+s)%2^32) = _
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [Scale.value v live good (fun _ => z.1) row (by decide) (fun r mem => by cases List.mem_singleton.mp mem; exact held.2.1),shl 193 z.1 small.1 (by decide)]

theorem copied {dw sw dst src sz mb cm f} (all : Total (ℓ.prog program) runs v.name)
    (sch : (ℓ.prog program).Scheduled runs) (visit : 1130 ≤ (S).pc → View.assigned t .output ∧ v.entry t ≤ k)
    (site : program.body[(S).pc]? = some (none,.cpBulk dw sw dst src sz mb cm f)) {xs : List (Src Nat)}
    (known : Project.Defined.uses (.cpBulk dw sw dst src sz mb cm f) = some xs) (args : (xs.mapM ((S).val Eₜ)).isSome) :
    Can Eₜ (S) (.cpBulk dw sw dst src sz mb cm f) := by
  have line := List.all_eq_true.mp copies _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  have start : ((v.run t).st 0).pc = 0 := by rw [v.start]; rfl
  have win := (Traffic.config h (u := t.1) (t := t.2)).small
  dsimp only at line
  split at line <;> rename_i eq
  · cases eq
    rename_i d y z mb'
    cases known
    have all {y} (hy : y ∈ _) := valued args (y := y) hy
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp (all (y := .reg d) (by simp))
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at line
    exact Access.loaded (u := t.1) h (v.run t) (v.start t) live site hn (round (facts v live good d (by simpa using line.2) n hn))
      (all (by simp)) (all (by simp))
  · rename_i none'
    obtain ⟨⟨p,d,s⟩,mem,at_⟩ := List.mem_map.mp (List.contains_iff_mem.mp line)
    dsimp only at at_
    have code := List.all_eq_true.mp outs _ mem
    simp only [Bool.and_eq_true,beq_iff_eq] at code
    have band := (by decide : ∀ z ∈ strips, 1495 ≤ z.1 ∧ z.1 ≤ 1834 ∧ z.2.2 ≤ 96 ∧ z.2.2%32 = 0) _ mem
    dsimp only at band
    rw [← at_,code.1.1] at site; cases site; cases known
    obtain ⟨role,entered⟩ := visit (by omega)
    obtain ⟨i,at'⟩ := v.within role entered live (by change 1130 ≤ _; omega) (by change _ ≤ 1852; omega)
    obtain ⟨hcol,hrow,hz⟩ := strip_corner v live good all sch role at' rfl mem at_.symm
    have small := Tile.small (o := true) v all sch role at'.bound (at'.lo.trans live)
    have plain {n : Nat} (lt : n < 2^31) : toInt 32 n = n := Scale.small_int lt
    exact Access.stored (u := t.1) h (v.run t) (v.start t) live (by rw [← at_]; exact code.1.1) hcol hrow hz
      (by rw [plain (by omega)]; omega) (by rw [plain (by omega)]; omega) (by rw [plain (by omega)]; omega) (by rw [plain (by omega)]; omega)
  cases eq _ _ _ _ _ _ _ _ _ rfl

end Lachesis.Gemm.Defined
