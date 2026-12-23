import Proofs.FA4.Matrix.Read
import Proofs.Kit.Matrix.Multiply

/-!
# The step and exact access order of each multiply
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {c t B i z : Nat} {p : Point} {a : Part}

/-- A, B and D in operand order. C, when read, occupies D's cells. -/
def left (c : Nat) (x : Mma) : List Loc :=
  if x.aTmem then rectangle c x.a 128 8 else tileBytes c x.a false

def right (c : Nat) (x : Mma) : List Loc := tileBytes c x.b x.transB

def dest (c : Nat) (x : Mma) : List Loc := rectangle c x.d 128 128

def reads (c : Nat) (x : Mma) : List (List Loc × AsyncOperand) :=
  inputFP x.aTmem x.accumulate (left c x) (right c x) (dest c x)

theorem dest_ne (c : Nat) (x : Mma) : dest c x ≠ [] := rectangle_nonempty (by decide) (by decide)

structure Located (env : Env Reg Loc) (c : Nat) (x : Mma) : Prop where
  legal : x.ok
  arithmetic : (x.arith env.arch).isSome
  write : env.mmaCells x = some (dest c x)
  read : env.mmaReads x = some (reads c x)

theorem Part.slot_lt (a : Part) (B i z : Nat) : a.slot B i z < 3 := Nat.mod_lt _ (by decide)

theorem Part.legal (hg : a.half < 2) (hj : a.j < 8) (B i z : Nat) :
    (a.op B i z).ok ∧ ((a.op B i z).arith Env.b300).isSome := by
  have h : ∀ (g : Fin 2) (s : Fin 3) (j : Fin 8) (acc : Bool) (tr : Bool),
      let x := if tr then pv g s j acc else qk g s j acc
      x.ok ∧ (x.arith Env.b300).isSome := by native_decide
  let P (x : Mma) := x.ok ∧ (x.arith Env.b300).isSome
  change P (a.op B i z)
  by_cases hp : a.isPV = true <;> simp only [op, hp, Bool.false_eq_true, ↓reduceIte]
  · exact h ⟨_,hg⟩ ⟨_,a.slot_lt B i z⟩ ⟨_,hj⟩ (z != 0 || a.j != 0) true
  · exact h ⟨_,hg⟩ ⟨_,a.slot_lt B i z⟩ ⟨_,hj⟩ (a.j != 0) false

theorem Part.located (hg : a.half < 2) (hj : a.j < 8)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (B i z c t : Nat) :
    Located (ℓ.env d c t) c (a.op B i z) := by
  obtain ⟨hok,har⟩ := Part.legal hg hj B i z
  have ht := a.slot_lt B i z
  have hm : (a.op B i z).m = 128 := by unfold op; split <;> rfl
  have hn : (a.op B i z).n = 128 := by unfold op; split <;> rfl
  have hdst : (ℓ.env d c t).mmaCells (a.op B i z) = some (dest c (a.op B i z)) := by
    have hw : (a.op B i z).masks = [] := by unfold op; split <;> rfl
    have ha : (a.op B i z).d + (a.op B i z).n ≤ 512 := by
      rw [hn]
      unfold op
      split <;> simp only [pv, qk] <;> omega
    rw [locate_D ℓ d c t (off := 0) (a := (a.op B i z).d) (by simp) _ ha]
    · simp [dest,rectangle,Mma.cells_of_masks hw,Mma.dRow,hm,hn,List.map_flatMap,Function.comp_def]
    · rintro ⟨r,n⟩ hp
      simpa [Mma.dRow,hm] using (Mma.mem_cells.1 hp).1
  refine ⟨hok, ?_, hdst, mmaReads_at ?_ (by unfold op; split <;> rfl) (by unfold op; split <;> rfl) ?_ ?_ hdst (dest_ne c _)⟩
  · change ((a.op B i z).arith ℓ.arch).isSome
    rwa [hc.arch]
  · change (ℓ.clusters).rank c * PTX.ctaSharedWindow = 0
    rw [KLaunch.clusters, hc.cluster, Clusters.rank_one, Nat.zero_mul]
  · unfold op
    split
    · simp only [pv, left, shape, MmaKind.k, MmaKind.bits, ↓reduceIte]
      exact locate_span ℓ d c t (m := 128) (n := 8) (a := 64 + 128*a.half + 8*a.j)
        (by decide) (by omega)
    · exact inTile.operand (q_in_tile hg hj) hd hc (by unfold qBase; omega) c t
  · have hu : kvBase (a.slot B i z) + 32768 ≤ 232448 := by unfold kvBase; omega
    unfold op
    split
    · exact inTile.operand (v_in_tile ht hj) hd hc hu c t
    · exact inTile.operand (k_in_tile ht hj) hd hc hu c t

theorem ProductSite.located (h : ProductSite B p)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (c t : Nat) :
    Located (ℓ.env d c t) c (product B p) :=
  Part.located h.2.1 h.2.2.1 hd hc B (p.outer-1) (key p) c t

section Step

variable {s s' : TState Reg} {r : StepOut Loc} {k : MmaKind} {u v w q en : Src Reg} {o : Nat}
  {aT : Option Nat} {ms : List (Src Reg)} {sc : Option ((Src Reg × Nat) × (Src Reg × Nat))} {cs : List (List Val × List Nat)}
  (h : ProductSite B p) (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
  (hx : (ℓ.env d c t).mmaOf s k u o v aT w q ms sc en = Option.some (product B p))

include h hd hc hx

theorem ProductSite.some :
    ∃ cs r s', Instr.step (ℓ.env d c t) s (.mma k u o v aT w q ms sc en) cs = Option.some (r,s') := by
  have f := h.located hd hc c t
  let vs := List.replicate (reads c (product B p)).length (Val.num 0)
  obtain ⟨ws,r,hr⟩ := mma_progress (vs := vs) (by simp [KLaunch.env, Front.threadEnv, (single_of hd).2]) hx f.legal f.arithmetic f.read f.write List.length_replicate
  exact ⟨_,_,_,hr⟩

theorem ProductSite.record
    (hs : Instr.step (ℓ.env d c t) s (.mma k u o v aT w q ms sc en) cs = Option.some (r,s')) :
    s' = s.adv ∧ (product B p).Record (reads c (product B p)) (dest c (product B p)) r := by
  have f := h.located hd hc c t
  exact mma_record (by simp [KLaunch.env, Front.threadEnv, (single_of hd).2]) hx f.read f.write (dest_ne c _) hs

end Step

end Lachesis.FA4.Matrix
