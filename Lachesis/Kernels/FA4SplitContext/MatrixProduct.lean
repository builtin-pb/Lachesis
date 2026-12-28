import Kernels.FA4SplitContext.MatrixGroups
import Kernels.FA4SplitContext.MatrixDots
import Kernels.FA4SplitContext.Units

/-! # Reading the event graph for a single issued product -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

open FA4Causal (Dots)
variable {tm ac : Bool} {col n av bv m pc : Nat} {A K : List Location}
  {r : Record} {P : ProductEvents H}

structure Product (H : History c S p f a) (t : S.Thread) (i : Nat)
    (tm ac : Bool) (col n : Nat) (A K : List Location) (P : ProductEvents H) : Prop where
  issue : H.X.ev P.issue = .own t (t,i) 0 (.issue (.mma col (128,n) false))
  single : ((H.runs t)[i]?).bind (·.own[0]?) = some [.issue (.mma col (128,n) false)]
  atCell : ProductAt H t.2.1.val col n P
  left : H.X.ev P.left = .unit P.issue
    ⟨A,.read .weak (.feed (if tm then .tmem else .src)) (H.X.rv P.left)⟩
  right : H.X.ev P.right = .unit P.issue ⟨K,.read .weak (.feed .src) (H.X.rv P.right)⟩
  acc : ac=true → Accumulated H t.2.1.val col n P
  unique : ∀ w, H.X.issueOf w = some P.issue → H.X.Writes w → w=P.write
  dots : ∀ l r c, H.X.rv P.left=.num l → H.X.rv P.right=.num r →
    (if ac then H.X.rv P.acc=.num c else c=0) → ∀ row < 128, ∀ m < n,
    Dots (fun k => Lachesis.bits l (16*(16*row+k)) 16) (fun k => Lachesis.bits r (16*(16*m+k)) 16)
      (Lachesis.bits c (32*(n*row+m)) 32) (Lachesis.bits P.packed (32*(n*row+m)) 32)

  cover : ∀ e b, H.X.ev e=.unit P.issue b →
    e=P.left ∨ e=P.right ∨ (ac=true ∧ e=P.acc) ∨ e=P.write

private theorem read_value {e q : H.E} {v : Val} {tag : AsyncOperand}
    (he : H.X.ev e=.unit q ⟨A,.read .weak (.feed tag) v⟩) :
    H.X.rv e=v := by rw [rv,acc?,he]; rfl

set_option maxHeartbeats 1200000 in
theorem emitted (U : H.Units)
    {q : H.E} (qe : H.X.ev q=.own t (t,i) 0 (.issue (.mma col (128,n) false))) (lane : MatrixLane t.2.1.val t)
    (hr : (H.runs t)[i]?=some r)
    (shape : (multiply pc t.2.1.val (op tm ac col n av bv) A K).shape m r) :
    ∃ P : ProductEvents H, P.issue=q ∧ Product H t i tm ac col n A K P := by
  obtain ⟨f',hf,v,pick,rfl⟩ := shape
  let D := cells t.2.1.val col n
  let vs := [v 0,v 1] ++ if ac then [v 2] else []
  let out := packedValue ((op tm ac col n av bv).outs f' vs) pick
  let a : Access Location Nat .unit := ⟨A,.read .weak (.feed (if tm then .tmem else .src)) (v 0)⟩
  let b : Access Location Nat .unit := ⟨K,.read .weak (.feed .src) (v 1)⟩
  let z : Access Location Nat .unit := ⟨D,.read .weak (.feed .acc) (v 2)⟩
  let y : Access Location Nat .unit := ⟨D,.write .weak out⟩
  have hr' : (H.runs t)[i]?=some ⟨[[.issue (.mma col (128,n) false)]],
      [a::b::(if ac then [z,y] else [y])]⟩ := by
    cases ac <;> exact hr
  obtain ⟨ix,unit,cover⟩ := U hr' qe
  have left : H.X.ev (ix 0)=.unit q
      ⟨A,.read .weak (.feed (if tm then .tmem else .src)) (v 0)⟩ := unit 0 a rfl
  have right : H.X.ev (ix 1)=.unit q ⟨K,.read .weak (.feed .src) (v 1)⟩ := unit 1 b rfl
  have acc (yes : ac=true) : H.X.ev (ix 2)=.unit q ⟨D,.read .weak (.feed .acc) (v 2)⟩ :=
    unit 2 z (by rw [if_pos yes]; rfl)
  have wr : H.X.ev (ix (if ac then 3 else 2))=.unit q ⟨D,.write .weak out⟩ :=
    unit _ y (by split <;> rfl)
  refine ⟨⟨q,ix 0,ix 1,ix 2,ix (if ac then 3 else 2),out⟩,rfl,qe,by rw [hr']; rfl,
    ⟨⟨t,i,lane,qe⟩,wr,packedValue_lt f' vs pick⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [read_value left]; exact left
  · rw [read_value right]; exact right
  · intro yes
    unfold Accumulated
    rw [read_value (acc yes)]
    exact acc yes
  · intro w src write
    obtain ⟨b',eb⟩ := unitOf_some src
    obtain ⟨k,lt,rfl⟩ := cover w b' eb
    cases k with
    | zero => rw [Writes,left,acc?,left] at write; contradiction
    | succ k =>
      cases k with
      | zero => rw [Writes,right,acc?,right] at write; contradiction
      | succ k =>
        split at lt
        · rename_i yes
          cases k with
          | zero => rw [Writes,acc yes,acc?,acc yes] at write; contradiction
          | succ k =>
            simp at lt
            obtain rfl : k=0 := by omega
            simp only [if_pos yes] <;> rfl
        · rename_i no
          simp at lt
          obtain rfl : k=0 := by omega
          simp only [if_neg no] <;> rfl
  · intro l r c' hl hkr hc row hr0 m hm
    have lv := (read_value left).symm.trans hl
    have rv := (read_value right).symm.trans hkr
    have result := packed_dots (A:=l) (B:=r) (C:=c') hf pick hr0 hm
    have eq : vs = [.num l,.num r] ++ if ac then [.num c'] else [] := by
      unfold vs
      rw [lv,rv]
      split
      · rename_i yes
        rw [if_pos yes] at hc
        rw [(read_value (acc yes)).symm.trans hc]
      rfl
    rw [← eq] at result
    split at result
    · exact result
    rename_i no
    rw [if_neg no] at hc
    subst c'
    simpa [Lachesis.bits] using result

  · intro w b' eb
    obtain ⟨k,lt,rfl⟩ := cover w b' eb
    cases ac <;> simp at lt <;> interval_cases k <;> simp

theorem product (U : H.Units) (pt : H.Present t) (lane : MatrixLane t.2.1.val t)
    (hr : (H.runs t)[i]?=some r)
    (shape : (multiply pc t.2.1.val (op tm ac col n av bv) A K).shape m r) :
    ∃ P, Product H t i tm ac col n A K P := by
  obtain ⟨q,qe⟩ := pt (i:=i) (k:=0) (j:=0) (x:=.issue (.mma col (128,n) false))
    (by obtain ⟨_,_,_,_,rfl⟩ := shape; rw [ownAt,hr]; rfl)
  obtain ⟨P,_,h⟩ := emitted U qe lane hr shape
  exact ⟨P,h⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.product
