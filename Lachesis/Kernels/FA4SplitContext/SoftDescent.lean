import Kernels.FA4SplitContext.SoftHalt

/-! # Following a missing lane of a warp

Following a missing post cannot cycle. The waiting lane already posted
at the held meeting, so an unposted lane held at another meeting is
strictly earlier. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Exec Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {σ : Stall c S p f a}
  {xs : List (Entry Location)} {i j k m n d w x : Nat} {b : σ.E}
  {rows : S.Thread → List (Entry Location)}

theorem Span.lower (span : Span H t xs m n)
    (h : (startup c f t (t.2.2.val/32)).length ≤ j) :
    m ≤ meetings (xs.take j) := by
  rw [← span.first]
  conv_rhs => rw [← Nat.add_sub_of_le h,List.take_add,W15.meetings_append]
  exact Nat.le_add_right _ _

def Within (σ : Stall c S p f a) (rows : S.Thread → List (Entry Location))
    (x w d : Nat) :=
  ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=x ∧ u.2.2.val/32=w ∧
    ∃ j, Prefix σ.H u (rows u) j ∧ Stalled σ u (rows u) j ∧
      meetings ((rows u).take j) ≤ d

variable (rnd : σ.Round 1)
  (suite : ∀ u : S.Thread, u.1.val=1 → u.2.1.val=x → u.2.2.val/32=w →
    Span σ.H u (rows u) m n)
include rnd suite

theorem lag (ht : t.1.val=1) (cta : t.2.1.val=x) (hw : t.2.2.val/32=w)
    (low : m ≤ d) (high : d < n) (absent : ¬W15.Joined σ.H t d) :
    Within σ rows x w d := by
  induction d using Nat.strong_induction_on generalizing t with
  | ind d ih =>
    have span := suite t ht cta hw
    rcases rnd.peers t ht with fin|⟨b,wait⟩
    · obtain ⟨_,run⟩ := span.path
      have pre := finished_prefix run fin
      exact (absent (pre.joined span.pulse σ.clean span.prior
        (span.first.trans_le low) (by rw [List.take_length,span.full]; exact high))).elim
    obtain ⟨j,prior,_,pre,stop⟩ := halt span rnd ht wait
    have le : meetings ((rows t).take j) ≤ d := by
      by_contra! lt
      exact absent (pre.joined span.pulse σ.clean prior (span.first.trans_le low) lt)
    rcases stop with stuck|⟨posted,⟨u,hu,hx,same,miss⟩,lt,_⟩
    · exact ⟨t,ht,cta,hw,j,pre,stuck,le⟩
    have before : meetings ((rows t).take j) < d :=
      lt_of_le_of_ne le (by rintro rfl; exact absent posted)
    obtain ⟨v,hv,cv,wv,i,seen,last,earlier⟩ :=
      ih _ before hu (hx.trans cta) (same.trans hw) (span.lower prior) lt miss
    exact ⟨v,hv,cv,wv,i,seen,last,earlier.trans le⟩

theorem descend (ht : t.1.val=1) (cta : t.2.1.val=x) (hw : t.2.2.val/32=w)
    (wait : σ.Waiting t b) :
    ∃ j, Prefix σ.H t (rows t) j ∧ Within σ rows x w (meetings ((rows t).take j)) := by
  have span := suite t ht cta hw
  obtain ⟨j,prior,_,pre,stop⟩ := halt span rnd ht wait
  refine ⟨j,pre,?_⟩
  rcases stop with stuck|⟨_,⟨u,hu,hx,same,miss⟩,lt,_⟩
  · exact ⟨t,ht,cta,hw,j,pre,stuck,le_rfl⟩
  exact lag rnd suite hu (hx.trans cta) (same.trans hw) (span.lower prior) lt miss

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.descend
