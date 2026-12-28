import Kernels.FA4SplitContext.MatrixProgressPiece
import Kernels.FA4SplitContext.MatrixProgressBank

/-! # Placement in the whole multiply script -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}

noncomputable def front (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) (b : Nat) :=
  Matrix.opening c p t ++ Matrix.choices (S.prog.env t) c (params t) b ++ offsets c (words c p.ℓ) b

def shift (c : FA4SplitContext.Call) (b : Nat) :=
  6+(inactiveOffers c ++ choiceOffers c b).length

theorem count_front (F : Frame H) (D : W15.Domains H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1) (hw : t.2.2.val/32=12) (hb : d<c.batch) :
    meetings (front c p t d)=shift c d := by
  have slots := (Tracks.acquire ht (handles F _ t ht rfl hw)).append (Tracks.scan F D ht)
  have reads := (Tracks.choices (b:=d) ht H).append (Tracks.offsets F R ht hb)
  have tot := ((slots.append reads).startup (v:=[]) (accept:=fun _ => True) ht).total
  simpa only [shift,inactiveOffers,front,Matrix.opening,boot,List.append_nil,List.append_assoc,
    List.cons_append,Nat.zero_add] using tot

private theorem opening_silent : ∀ y ∈ Matrix.opening c p t, Silent y := by
  unfold Matrix.opening Matrix.scan inputs fetch countRead
  split_ifs <;> simp [arguments,prologue,acquire,Tile.rounds]

theorem silent_idle {pc fp odd} :
    (resting c p t)[j]?≠some (Tile.observe pc fp odd) := by
  intro seen
  have no : ∀ y ∈ resting c p t, Silent y := by
    refine List.forall_mem_append.mpr ⟨opening_silent,?_⟩
    simp [Matrix.close]
  exact no _ (List.mem_of_getElem? seen) _ _ _ rfl

theorem silent_front : ∀ y ∈ front c p t d, Silent y := by
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨opening_silent,?_⟩,by simp [offsets]⟩
  unfold Matrix.choices Matrix.prior
  split <;> simp [offsets]

theorem observed {fp : List Location} {odd : Bool}
    (F : Frame H) (D : W15.Domains H) (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1) (hw : t.2.2.val/32=12)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (get : (working c p f t B.b)[j]?=some (Tile.observe pc fp odd)) :
    (fp=shared t.2.1.val 2368 8 ∧ odd=false) ∨
    ∃ m, meetings ((working c p f t B.b).take j)=shift c B.b + m ∧
      m < cursor (Soft.size B-1)+12 ∧ Probe t.2.1.val (Soft.size B-1) m fp odd := by
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [owner] at ticket
  have len : iterations c t.2.1.val B.b=Soft.size B-1 := by rw [iterations,ticket.2.2.2.2];rfl
  let ys := Matrix.visit (S.prog.env t) (Soft.lead f t) t.2.1.val 0 0 (Soft.size B-1)
  have eq : working c p f t B.b = front c p t B.b ++
      (ys ++ (pickup t.2.1.val c.batch 0 ++ Matrix.close (S.prog.env t) t.2.1.val)) := by
    rw [working,len,List.append_assoc,List.append_assoc];rfl
  rw [eq] at get ⊢
  rcases lt_or_ge j (front c p t B.b).length with early|le
  · rw [List.getElem?_append_left early] at get
    exact (silent_front _ (List.mem_of_getElem? get) _ _ _ rfl).elim
  rw [List.getElem?_append_right le] at get
  rw [List.take_append,List.take_of_length_le le,W15.meetings_append,count_front F D R ht hw B.hb]
  let i := j-(front c p t B.b).length
  rcases lt_or_ge i ys.length with early|late
  · rw [List.getElem?_append_left early] at get
    rw [List.take_append_of_le_length early.le]
    apply Or.inr
    have plan : Piece t.2.1.val (Soft.size B-1) 0 ys (cursor (Soft.size B-1)+12) := Piece.visit
    have seen := plan.2 get
    rw [Nat.zero_add] at seen
    refine ⟨_,rfl,?_,seen⟩
    cases seen with
    | query hh early => unfold cursor;omega
    | ring hk before _ => exact before.trans_le (by unfold releaseRank cursor;split_ifs <;> omega)
    | prob _ hj _ _ last _ => unfold cursor at last ⊢; omega
  rw [List.getElem?_append_right late] at get
  change (pickup t.2.1.val c.batch 0 ++ Matrix.close (S.prog.env t) t.2.1.val)[i-ys.length]?=some _ at get
  generalize i-ys.length=k at get
  have rest : ∀ y ∈ (pickup t.2.1.val c.batch 0 ++ Matrix.close (S.prog.env t) t.2.1.val).drop 1,
      Silent y := by simp [pickup,Matrix.close]
  cases k with
  | zero =>
    have e : Tile.observe 2152 (shared t.2.1.val 2368 8) false=Tile.observe pc fp odd :=
      Option.some.inj get
    have test : (Tile.observe pc fp odd).shape 0
        ⟨[[.acc ⟨shared t.2.1.val 2368 8,.read (.strong .relaxed .cta) (.test (.parity false)) (.num 0)⟩],
          [.acc ⟨shared t.2.1.val 2368 8,.read (.strong .acquire .cta) (.wait (.parity false)) (.num 0)⟩]],[]⟩ :=
      by rw [←e];exact ⟨_,_,rfl⟩
    obtain ⟨_,_,same⟩ := test
    cases same
    exact .inl ⟨rfl,rfl⟩
  | succ k =>
    exact (rest _ (List.mem_of_getElem? (i:=k) (by rw [List.getElem?_drop,Nat.add_comm];exact get))
      _ _ _ rfl).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
