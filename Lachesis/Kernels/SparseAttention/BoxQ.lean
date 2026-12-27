import Kernels.SparseAttention.BoxHead
import Kernels.SparseAttention.BoxMove
import Kernels.SparseAttention.Sync

/-! # Each of the query's ten loads. Both phases receive their whole credit. -/

namespace Lachesis.SparseAttention
open Front Flow

namespace Box.Head

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Head} {r s i : Nat}

def host (a : Head) (k : KLaunch) (r i : Nat) :=
  (indices 64 a.width).map fun q => hostAt k (a.atGlobal k r i q)

def bank (a : Head) (c s i : Nat) :=
  (indices 64 a.width).map fun q => sm c (a.atShared s i q)

theorem move (H : Setup k d) {dw : Win} (hw : dw = .sp .shared ∨ dw = .cluster)
    (hr : r < rows k) (hs : s < 3) (hi : i < a.strips) :
    let ps := pairs (indices 64 a.width) (fun _ => true) (a.atGlobal k r i) (a.atShared s i)
    (ps.filterMap (·.1)).mapM ((env k d t).locate (.sp .global) 1) = some (a.host k r i) ∧
    (ps.filter (·.1.isSome)).mapM (fun p => (env k d t).locate dw 1 p.2) = some (a.bank t.1 s i) ∧
    (ps.filter (·.1.isNone)).mapM (fun p => (env k d t).locate dw 1 p.2) = some [] := by
  have h := Box.partition (js := indices 64 a.width) (P := fun _ => true)
    (A := a.atGlobal k r i) (B := a.atShared s i) H hw (t := t)
    (fun _ hq _ => global H t hr hi hq) (fun ⟨_,_,_⟩ hq => shared hs hi hq)
  simpa only [host,bank,List.filter_true,Bool.not_true,List.filter_false,List.map_nil] using h

theorem nonnegative (a : Head) (r i : Nat) : ∀ x ∈ a.point r i, 0 ≤ x := by
  simp [point]
  exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem xyz (H : Setup k d) (hr : r < rows k) (hi : i < a.strips) :
    [toInt 32 (a.width*i),toInt 32 0,toInt 32 r] = a.point r i := by
  have small {n : Nat} (h : n < 2^31) : toInt 32 n = n := by
    unfold toInt; rw [Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
  rw [point,small (n := r) (by have := H.rows_lt; omega),small (n := 0) (by decide),
    small (by rcases a with ⟨_ | _⟩ | _ <;> simp only [strips,width] at * <;> omega)]
  rfl

theorem one (H : Setup k d) (hr : r < rows k) (hi : i < a.strips) :
    (entry k a.idx).2.rows [a.point r i] (adr (a.start s i)) =
      some (pairs (indices 64 a.width) (fun _ => true) (a.atGlobal k r i) (a.atShared s i)) := by
  simp [Tmap.rows,bytes H hr hi]

end Box.Head
open Box

def Box.qbar (rot : Bool) := if rot then 229408 else 229400

def Tree.qLoad (k : KLaunch) (c r s : Nat) (rot : Bool) (i phase : Nat) : Tree → Tree :=
  let a := Head.q rot
  Tree.record (some (.arrive (qbar rot) phase (1+i))) fun w =>
    tileRec (a.host k r i) (a.bank c s i) (mb c (qbar rot)) [] (64*(a.width*2))
      (w.unit 0 1) (w.unit 0 2)

theorem Walk.qLoad {k : KLaunch} {d : KDecoded} {t : Thread k}
    {r s i phase n pc m : Nat} {rot : Bool} {b : Regs} {q : Tree}
    {dst src x y z bar : Src Nat}
    (H : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.cpBulk .cluster (.sp .global) dst src
      (.tile [[x,y,z]]) (some bar) none false))
    (hr : r < rows k) (hs : s < 3) (hi : i < (Head.q rot).strips)
    (hd : opd 0 b dst = some (adr ((Head.q rot).start s i)))
    (hm : opd 0 b src = some (place (entry k (Head.q rot).idx).1))
    (hbar : opd 0 b bar = some (adr (qbar rot)))
    (hx : opd 0 b x = some ((Head.q rot).width*i))
    (hy : opd 0 b y = some 0) (hz : opd 0 b z = some r)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.qLoad k t.1 r s rot i phase q) := by
  refine record H (after := fun _ _ st => st.adv) hp hc ?_ (fun _ _ _ h => ⟨_,h.next,cont⟩)
  intro st h w v
  let a := Head.q rot
  have T := H.ofText t
  have hx := h.kn.opd T hx
  have hy := h.kn.opd T hy
  have hz := h.kn.opd T hz
  have hbar' : qbar rot + 8 ≤ smBytes ∧ qbar rot % 8 = 0 := by cases rot <;> decide
  have col : (entry k a.idx).2.im2col = none := by unfold a; cases rot <;> rfl
  obtain ⟨ls,ld,lf⟩ := Head.move (t := t) H (.inr rfl) hr hs hi
  have step := Box.load (bs := [[x,y,z]]) H (.inr rfl) (h.kn.opd T hd) (h.kn.opd T hm)
    (h.kn.opd T hbar) (by simp [hx,hy,hz]) (cs := [a.point r i])
    (by simp only [List.mapM_cons,List.mapM_nil,hx,hy,hz,Option.map_some,Option.bind_eq_bind,
          Option.bind_some,Option.pure_def,a,Head.xyz H hr hi])
    (lookup H t a.idx) (valid H t a.idx).2 col (.inl rfl) (Head.base_ok hs hi) hbar'
    (Head.one H hr hi) ls ld lf w v
  rw [show (pairs (indices 64 a.width) (fun _ => true) (a.atGlobal k r i) (a.atShared s i)).length =
    64*(a.width*2) by rw [pairs,List.length_map,length_indices]] at step
  exact step

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.qLoad
