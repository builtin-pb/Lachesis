import Kernels.SparseAttention.MemoryMatrix

/-! # All turns of warp eight -/

namespace Lachesis.SparseAttention.Memory.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
    {t : Thread k} {q : Tree} {s : Cursor} {r p I i j u n o : Nat} {P : Sites}

private theorem qk {a : Nat}
    (site : ∀ x, Effect none x (Tree.qk t.1 a i .done) → P s none x)
    (more : Checks P s.issue q) : Checks P s (Tree.qk t.1 a i q) := by
  refine emit rfl site ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  rfl

private theorem keys (hj : j < tiles k r) (hu : u < 2)
    (vis : ∀ s tick x, Matrix t r p I s tick x → P s tick x)
    (more : Checks P (block (229488+16*((I+j)%3)+8*u) ((I+j)/3+1) 8) q) :
    Checks P s (Tree.keyBlock t.1 ((I+j)%3) ((I+j)/3) u q) := by
  refine arrive (by omega) (wait (by omega) (fence ?_))
  refine batch (pos := block (229488+16*((I+j)%3)+8*u) ((I+j)/3+1)) ?_ more
  intro i hi _ rest
  exact qk (fun _ ev => vis _ _ _ (.main hj hu hi ev)) rest

private theorem scores (hj : j < tiles k r)
    (vis : ∀ s tick x, Matrix t r p I s tick x → P s tick x)
    (more : ∀ s, Checks P s q) :
    Checks P s (Tree.scores t.1 p (I+j) j q) := by
  have main : ∀ s, Checks P s (Tree.keys t.1 ((I+j)%3) ((I+j)/3) q) :=
    fun _ => keys hj (by decide) vis (keys hj (by decide) vis
      (commit (by unfold Bank.Cell; omega) vis (more _)))
  unfold Tree.scores
  refine wait (by decide) (fence (wait (by decide) (fence (fence (fence ?_)))))
  refine qk (fun _ ev => vis _ _ _ (.rotary hj (by decide : 0 < 2) ev)) ?_
  refine qk (fun _ ev => vis _ _ _ (.rotary hj (by decide : 1 < 2) ev)) (commit (by unfold Bank.Cell; decide) vis ?_)
  split
  · exact wait (by decide) (main _)
  · exact main _

private theorem product (hj : j < tiles k r) (hu : u < 2) (hi : i < 4)
    (vis : ∀ s tick x, Matrix t r p I s tick x → P s tick x)
    (more : Checks P (block 229552 (I+j+1) (2*i+u+1)) q) :
    Checks P (block 229552 (I+j+1) (2*i+u))
      (Tree.pv t.1 ((I+j)%3) u i (if i = 0 then j != 0 else true) q) := by
  have eq : (if i = 0 then j != 0 else true) = (j != 0 || i != 0) := by
    by_cases h : i = 0 <;> simp [h]
  rw [eq]
  refine emit rfl (fun _ ev => vis _ _ _ (.product hj hu hi ev)) ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  rfl

private theorem products (hj : j ≤ tiles k r)
    (vis : ∀ s tick x, Matrix t r p I s tick x → P s tick x)
    (more : ∀ s, Checks P s q) :
    Checks P s (Tree.products t.1 (I+j) j q) := by
  cases j with
  | zero => exact more _
  | succ j =>
    rw [Tree.products,ite_eq_right (by omega),show I+(j+1)-1 = I+j by omega,
      show (j+1 != 1) = (j != 0) by simp]
    refine wait (by omega) (fence (fence ?_))
    refine batch (pos := fun i => block 229552 (I+j+1) (2*i)) ?_ (commit (by unfold Bank.Cell; omega) vis (more _))
    intro i hi _ rest
    exact product hj (by decide : 0 < 2) hi vis (product hj (by decide : 1 < 2) hi vis rest)

private theorem turns (hj : j+n = tiles k r)
    (vis : ∀ s tick x, Matrix t r p I s tick x → P s tick x)
    (more : ∀ s, Checks P s q) :
    Checks P s (Tree.turns t.1 p q (I+j) j n) := by
  induction n generalizing j s with
  | zero => exact products (by omega) vis more
  | succ n ih =>
    rw [Tree.turns]
    exact scores (by omega) vis (fun _ => products (by omega) vis
      (fun _ => ih (j := j+1) (by omega)))

theorem issuer (h : Setup k d) (jobs : Jobs k t.1 (tasks k runs t.1)) (hw : wp t = 8) :
    Checks (Issued runs t) s (Tree.issuer t (tasks k runs t.1)) := by
  refine elect ?_
  split
  swap
  · exact exit
  rename_i chosen
  refine param (param ?_)
  suffices ∀ r xs p I, Jobs k r xs → r < rows k →
      (∀ a b c, Visit k r p I xs a b c → Visit k t.1 0 0 (tasks k runs t.1) a b c) →
      ∀ s, Checks (Issued runs t) s (Tree.issueRows k t.1 r p I xs) from
    this _ _ _ _ jobs (h.cta t) (fun _ _ _ v => v) _
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr cast s
    rw [Tree.issueRows,Tree.issueRow]
    have vis := fun s tick x (e : Matrix t _ p I s tick x) =>
      show Issued runs t s tick x from ⟨hw,chosen,_,_,_,cast _ _ _ .here,e⟩
    exact count h hr (query vis (fun _ => turns (j := 0) (Nat.zero_add _) vis
      (fun _ => response exit)))
  | next _ ans valid _ ih =>
    intro hr cast s
    rw [Tree.issueRows,Tree.issueRow,ans]
    have vis := fun s tick x (e : Matrix t _ p I s tick x) =>
      show Issued runs t s tick x from ⟨hw,chosen,_,_,_,cast _ _ _ .here,e⟩
    exact count h hr (query vis (fun _ => turns (j := 0) (Nat.zero_add _) vis
      (fun _ => response (ih _ _ valid (fun _ _ _ v => cast _ _ _ (.later ans v)) _))))

end Lachesis.SparseAttention.Memory.Checks
#print axioms Lachesis.SparseAttention.Memory.Checks.issuer
