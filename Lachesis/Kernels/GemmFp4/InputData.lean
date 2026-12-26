import Kernels.GemmFp4.BaseRead
import Kernels.GemmFp4.RingBytes

/-! # The input bytes in a lane's asynchronous load -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

/- **The record of a load**: it reads bytes of an input and fills its buffer in the pair's other CTA, each place with the byte that its
box says (`brought`), which its unit reads at the same place of its list, or with a zero past the tensor's end. -/
include h in
theorem Did.loads (D : Did runs t (inStep ℓ N q) m r) (hq : q ∈ ships) : ∃ ls ld lf y w,
    r = ⟨[[.issue .bulkMb]],[[⟨ls,.read .weak (.feed .src) y⟩,⟨ld,.copy 0⟩,
      .signal (bytes (2 * pair t) (full' (N%5)) 8) (.mb 0 (-((slab (N%5) q).2 : Int))) w] ++
        if lf.isEmpty then [] else [⟨lf,.write .weak 0⟩]]⟩ ∧ (∀ l ∈ ls, ∃ n, Stage.Input ℓ n ∧ ℓ.allocLoc 1 n = some l) ∧
      (∀ l, l ∈ ld ++ lf ↔ ∃ j < (slab (N % 5) q).2, l = octet (other t) ((slab (N % 5) q).1 + j)) ∧
      (∀ (p : Nat) l, ld[p]? = some l → ∃ j < (slab (N % 5) q).2, ∃ g l', l = octet (other t) ((slab (N % 5) q).1 + j) ∧
        brought ℓ (pair t) (1 - rank t) N q j = some g ∧ ℓ.allocLoc 1 g = some l' ∧ ls[p]? = some l') ∧
      ∀ l ∈ lf, ∃ j < (slab (N % 5) q).2, l = octet (other t) ((slab (N % 5) q).1 + j) ∧ brought ℓ (pair t) (1 - rank t) N q j = none := by
  obtain ⟨s,z,run⟩ := D.took
  obtain ⟨a,tile,map,call,placed,box⟩ := load_lays (t := t) (N := N) (y := data s) h hq
  rw [call] at run
  obtain ⟨ls,ld,lf,y,w,e,reads,rest⟩ := h.box_record (Nat.mod_lt _ (by decide)) (by unfold slab; split <;> dsimp only [bufA,bufB,bufSA,bufSB] <;> omega) placed box run
  exact ⟨ls,ld,lf,y,w,e,fun l hl => have ⟨_,_,f,a⟩ := reads l hl; ⟨_,brought_input f,a⟩,rest⟩


theorem ship_step (made : Made t (wins ℓ t) p) (line : p.pc ∈ ships) :
    kind t = 5 ∧ wins ℓ t ∧ ∃ N, N < turns ℓ (pair t) * steps ℓ ∧ p = inStep ℓ N p.pc := by
  have all : ∀ q ∈ ships, q = 257 ∨ q = 266 ∨ q = 279 ∨ q = 291 ∨ q = 301 := by decide
  rcases all _ line with e|e|e|e|e <;> (
    locate made e with w
    obtain ⟨i,hi,k,hk,rfl,w5,win⟩ := w
    replace hk : k < steps ℓ := by simpa [w5] using hk
    refine ⟨w5,win,i*steps ℓ+k,?_,step_form hk⟩
    have := Nat.mul_le_mul_right (steps ℓ) hi
    rw [Nat.succ_mul] at this
    omega)

include h in
theorem Did.ship {z : Access Loc Nat .unit} (d : Did runs t p m r) (pay : p.pc ∈ payLines)
    (hit : (r.unit[i]?).bind (·[j]?) = some z) (mv : moves z.op) : p.pc ∈ ships := by
  obtain ⟨s,v,run⟩ := d.took
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp hit
  have visit := List.mem_of_getElem? hb
  have call := gives (x := data s) h d.made pay
  generalize callAt t p (data s) = inst at run call
  cases call with
  | arrive real due names pay told =>
    obtain ⟨_,rfl⟩ := arrival_record (h.mbar names real.off.1 real.off.2) told.2 run
    simp at hu
  | commit all =>
    obtain ⟨w,n,x,real,_,_,rfl,_⟩ := all 0 (by decide)
    obtain ⟨_,_,rfl⟩ := h.commit_record real.off.1 real.off.2 run
    have list := List.mem_of_getElem? hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at list
    rcases list with rfl|rfl <;> cases List.mem_singleton.mp visit <;> contradiction
  | load hi big pay brings => exact (by decide : ∀ x ∈ boxes, x.1 ∈ ships) _ brings

end Lachesis.GemmFp4
