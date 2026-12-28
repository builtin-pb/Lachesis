import Kernels.FA4SplitContext.MatrixCloseTrail
import Kernels.FA4SplitContext.MatrixSafeValue

/-! # The successive allocator states

One grant consumes all 16 allocation units. The lane then gives up
the right to allocate and returns every unit before exiting. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {B : Book H t} {b : Access Location Empty .thread}

def stock : Nat → Val
  | 0 => .tmem [.init]
  | 1 => .tmem [⟨TmemState.init.sizes.set 0 16,16⟩]
  | 2 => .tmem [⟨TmemState.init.sizes.set 0 16,0⟩]
  | _ => .tmem [⟨TmemState.init.sizes,0⟩]

theorem stock_obj (n : Nat) : (stock n).obj := by unfold stock; split <;> rfl

namespace Posting

variable (F : Frame H) (tid : t.2.2.val=384)
include F tid

theorem initial (post : Posting B 0 e) : H.X.rv e = stock 0 := by
  obtain ⟨fp,rd,_,_,ni,_⟩ := post.info
  refine initial_object H.ok rd ni ⟨_,post.contains⟩ (stock_obj _) ?_ ?_
  · intro y l hi hy hl
    obtain rfl : l=Room.word t.2.1.val := by simpa [In,fp] using hl
    obtain ⟨l,z,ev⟩ := hi
    simp only [In,Exec.fp,ev,List.mem_singleton] at hy
    subst l
    rw [wv,ev,H.graph.initial_value ev]
    exact Launches.init_word (S:=S) ⟨1,by simp [H.launches]⟩ (l:=.alloc t.2.1.val 1) nofun
  intro y l _ hi hy hl ne
  obtain rfl : l=Room.word t.2.1.val := by simpa [In,fp] using hl
  obtain ⟨m,tag⟩ := postings F B tid hi hy
  cases m with
  | zero => exact (ne (tag.once post)).elim
  | succ => exact (post.before tag (Nat.zero_lt_succ _)).1

theorem following (post : Posting B (n+1) e) (prior : Posting B n w)
    (written : H.X.wv w = stock (n+1)) : H.X.rv e = stock (n+1) := by
  obtain ⟨fp,rd,_,_,ni,_⟩ := post.info
  obtain ⟨fw,_,wr,_,nw,_⟩ := prior.info
  obtain ⟨ca,ne⟩ := prior.before post (Nat.lt_succ_self _)
  rw [← written]
  refine LemLast.rv_last H.ok rd ni wr (fw.trans fp.symm) nw ne ca ?_
    (.inl ⟨by rw [written];exact stock_obj _,by rw [fp];simp⟩)
  rintro y _ ⟨l,hy,hl⟩ hi yw ye
  obtain rfl : l=Room.word t.2.1.val := by simpa [In,fp] using hl
  obtain ⟨m,tag⟩ := postings F B tid hi hy
  rcases lt_trichotomy m n with lt|rfl|lt
  · exact .inl (tag.before prior lt).1
  · exact (yw (tag.once prior)).elim
  rcases Nat.eq_or_lt_of_le lt with rfl|gt
  · exact (ye (tag.once post)).elim
  exact .inr (post.before tag gt).1

omit F tid in
private theorem valid (move : Move t.2.1.val n b)
    (ev : H.X.ev e=.own t (t,i) 2 (.acc b)) (rv : H.X.rv e=stock n) :
    H.X.wv e=stock (n+1) ∧ ∀ op ∈ H.X.acc? e, op.2.defined := by
  cases move with
  | @enter d v fit =>
    have eq : v = stock 0 := by simpa [Exec.rv,acc?,ev,Op.mapR,Op.rv?] using rv
    subst v
    have bound : TmemState.fits .init d 16 = true := by
      simpa [stock,Val.fits] using fit (by decide)
    unfold TmemState.fits at bound
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bound
    have : allocUnits=16 := rfl
    obtain rfl : d=0 := by omega
    refine ⟨by rw [wv,acc?,ev];rfl,?_⟩
    intro op h
    simp [acc?,ev,Op.mapR] at h
    subst op
    rfl
  | @give v =>
    have eq : v = stock 1 := by simpa [Exec.rv,acc?,ev,Op.mapR,Op.rv?] using rv
    subst v
    refine ⟨by rw [wv,acc?,ev];rfl,?_⟩
    intro op h
    simp [acc?,ev,Op.mapR] at h
    subst op
    rfl
  | @leave v =>
    have eq : v = stock 2 := by simpa [Exec.rv,acc?,ev,Op.mapR,Op.rv?] using rv
    subst v
    refine ⟨by rw [wv,acc?,ev];rfl,?_⟩
    intro op h
    simp [acc?,ev,Op.mapR] at h
    subst op
    rfl

theorem value (post : Posting B n e) :
    H.X.wv e=stock (n+1) ∧ ∀ op ∈ H.X.acc? e, op.2.defined := by
  induction n generalizing e with
  | zero =>
    have rv := initial F tid post
    obtain ⟨_,_,ev,tag,_⟩ := post
    exact valid tag ev rv
  | succ n ih =>
    obtain ⟨w,prev⟩ := post.prior tid
    have rv := following F tid post prev (ih prev).1
    obtain ⟨_,_,ev,tag,_⟩ := post
    exact valid tag ev rv

end Posting
end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.Posting.value
