import Proofs.FA4.Matrix.Product
import Proofs.FA4.Matrix.Lane

/-!
# The records used by the Tensor Memory proof

Only O's intermediate rescalings can be skipped. The argument for ordering reads and writes therefore asks for earlier products and P stores, and never presupposes that a rescaling occurred.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {t : Thread ℓ} {p : Point} {w : Bool} {r : StepOut Loc}

def multiplyAt (ℓ : KLaunch) (t : Thread ℓ) (w : Bool) (p : Point) : Prop :=
  p.outer ≤ passes ℓ t.1 ∧ t.2.val/32 = 12 ∧ w ∧ ProductSite (keys ℓ) p

def transferAt (ℓ : KLaunch) (t : Thread ℓ) (p : Point) : Prop :=
  p.outer ≤ passes ℓ t.1 ∧ LaneSite (keys ℓ) t.2 p

def required (ℓ : KLaunch) (t : Thread ℓ) (w : Bool) (p : Point) : Prop :=
  multiplyAt ℓ t w p ∨ transferAt ℓ t p ∧ (p.pc < 3572 ∨ 4042 ≤ p.pc)

def LaneRecord (ℓ : KLaunch) (t : Thread ℓ) (p : Point) (r : StepOut Loc) : Prop :=
  (∃ d s mt, r.own = [.issue (if laneStore p.pc then .tcSt else .tcLd)] ::
    syncEvs (ℓ.env d t.1 t.2) s (laneAddr t.2 p.pc) false mt) ∧
  ∃ u : List (Access Loc Nat .unit), r.unit = [u] ∧ u.length = laneN p.pc ∧
    ∀ j : Nat, j < laneN p.pc →
      let l : Loc := .cell t.1 (t.2.val%128) (laneCol t.2 p.pc+j)
      if laneStore p.pc then ∃ n, u[j]? = some ⟨[l], .write .weak n⟩
      else ∃ v, u[j]? = some ⟨[l], .read .weak (.feed .tmem) v⟩

def Records (ℓ : KLaunch) (t : Thread ℓ) (w : Bool) (p : Point) (r : StepOut Loc) : Prop :=
  (multiplyAt ℓ t w p ∧ (product (keys ℓ) p).Record
    (reads t.1 (product (keys ℓ) p)) (dest t.1 (product (keys ℓ) p)) r) ∨
  (transferAt ℓ t p ∧ LaneRecord ℓ t p r)

section Step

variable {d : KDecoded} {s s' : TState Reg} {b : Src Reg} {mt : Meet} {h : Nat}
  (ht : transferAt ℓ t p)
  (hb : s.val (ℓ.env d t.1 t.2) b = some (laneAddr t.2 p.pc))
  (hf : s'.fault = false)

include ht hb hf

theorem Records.load {ds : List Reg} {vs : List (Val × Nat)}
    (hn : ds.length = laneN p.pc) (hw : laneStore p.pc = false)
    (hs : Instr.step (ℓ.env d t.1 t.2) s (.tcLd .s32x32b false ds b 0 h) (mt,vs) = some (r,s')) :
    Records ℓ t w p r := by
  obtain ⟨hv,-,hr,-⟩ := tc_load_step hb ht.2.mod_addr (ht.2.size hn) hs hf
  subst r
  right
  refine ⟨ht, ⟨d,s,mt,?_⟩, _, rfl, ?_, ?_⟩
  · rw [hw, ht.2.mod_addr]
    rfl
  · rw [fragment_length, hv, hn]
  · intro j hj
    rw [hw]
    obtain ⟨v,-,he⟩ := fragment_has (xs := vs) (c := t.1) (t := t.2) (a := laneCol t.2 p.pc)
      (op := fun v => .read .weak (.feed .tmem) v.1) (j := j) (by rwa [hv,hn])
    exact ⟨_,he⟩

theorem Records.store {xs : List (Src Reg)} {ws : List Nat}
    (he : xs.mapM (s.val (ℓ.env d t.1 t.2)) = some ws)
    (hn : xs.length = laneN p.pc) (hw : laneStore p.pc = true)
    (hs : Instr.step (ℓ.env d t.1 t.2) s (.tcSt .s32x32b false b 0 h xs) mt = some (r,s')) :
    Records ℓ t w p r := by
  obtain ⟨hr,-⟩ := tc_store_step hb ht.2.mod_addr (ht.2.size hn) he hs hf
  have hv := (mapM_getElem? he).1
  subst r
  right
  refine ⟨ht, ⟨d,s,mt,?_⟩, _, rfl, ?_, ?_⟩
  · rw [hw, ht.2.mod_addr]
    rfl
  · rw [fragment_length, hv, hn]
  · intro j hj
    rw [hw]
    obtain ⟨v,-,he⟩ := fragment_has (xs := ws) (c := t.1) (t := t.2) (a := laneCol t.2 p.pc)
      (op := fun v => .write .weak (v%2^32)) (j := j) (by rwa [hv,hn])
    exact ⟨_,he⟩

end Step

end Lachesis.FA4.Matrix
