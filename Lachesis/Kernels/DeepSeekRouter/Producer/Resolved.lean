import Kernels.DeepSeekRouter.Producer.Initial
import Kernels.DeepSeekRouter.Producer.Posted

/-! # Receipt of every input used by a selecting warp -/

namespace Lachesis.Router.Producer.Election
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {E : Election P} {r i : Nat} {W : Token g A.ℓ S r}

private theorem whole (p : Nat) (k : KLaunch) : (k.word p).field 0 4 = k.word p := by
  simp only [Nat.field,pow_zero,Nat.div_one]
  exact Nat.mod_eq_of_lt (word_lt k p)

private theorem gateValue (fresh : H.Fresh) {t : S.Thread} (ht : t.1.val = 0)
    {e : H.E} {j : Nat} {v : Val}
    (ev : H.X.ev e = .own t (t,j) 0 (.acc ⟨logitBytes (S:=S) g A.ℓ t,.read .weak .ret v⟩)) :
    v = .num (gateWord g A.ℓ (row t) (tid t)) := by
  obtain ⟨hrow,hi⟩ := limits H ht
  have lt : slot t < 256*rows A.ℓ := by unfold slot; omega
  cases g with
  | fp32 =>
    have h := fresh.input (o:=4*slot t) (d:=0) (n:=4) ht (.inr rfl)
      (by change 4*slot t+4 ≤ 4*(256*rows A.ℓ); omega) (by decide) ev
    rw [whole] at h
    exact h
  | bf16 =>
    unfold logitBytes at ev
    rw [show Gate.bf16.width * slot t = 4*(slot t/2)+2*(slot t%2) by change 2*slot t = _;omega] at ev
    exact fresh.input (o:=4*(slot t/2)) (d:=2*(slot t%2)) (n:=2) ht (.inr rfl)
      (by change 4*(slot t/2)+4 ≤ 2*(256*rows A.ℓ);omega) (by omega) ev

theorem Traced.received (T : E.Traced W) (F : Frame H) (C : E.Complete)
    (fresh : H.Fresh) (R : E.SharedRead) : ∃ sums, W.Received sums := by
  obtain ⟨sums,leads⟩ := W.leaders H
  refine ⟨sums,W.received sums ?_ ?_ ?_ leads ?_ (T.shared C R leads)⟩
  · intro i hi
    have ht := W.producer i hi
    rw [T i hi]
    obtain ⟨⟨e,ev⟩,_⟩ := C.seen ht (E.laneTrace _ ht).has_bias
    have b := fresh.input (o:=4*tid (W.lane i)) (d:=0) (n:=4) ht (.inl rfl)
      (by change 4*tid (W.lane i)+4 ≤ 4*256; rw [W.thread i hi]; omega) (by decide) ev
    rw [whole,W.thread i hi] at b
    exact b
  · intro i hi
    have ht := W.producer i hi
    rw [T i hi]
    obtain ⟨⟨e,ev⟩,_⟩ := C.seen ht (E.laneTrace _ ht).has_logit
    have h := gateValue fresh ht ev
    rw [W.cta _ hi,W.thread _ hi] at h
    exact h
  · intro i hi m hm q
    let j := i/32*32+q.val
    have hj : j < 256 := by unfold j;omega
    have peer : Peers (S:=S) (W.lane i) (W.lane j) :=
      ⟨(W.producer _ hj).trans (W.producer _ hi).symm,(W.cta _ hj).trans (W.cta _ hi).symm,by
        change tid (W.lane j)/32 = tid (W.lane i)/32
        rw [W.thread _ hj,W.thread _ hi];unfold j;omega⟩
    rw [T _ hi,T _ hj]
    exact C.offered (W.producer _ hi) peer hm q (by unfold lane;rw [W.thread _ hj];unfold j;omega)
  · intro i hi
    have lo : i < 256 := by omega
    have h : lane (W.lane i) = i := by unfold lane;rw [W.thread _ lo];omega
    have saved := C.saved F (W.producer _ lo) (W.zero i (by omega)) (by omega)
    rw [h,← T _ lo] at saved
    exact saved

#print axioms Traced.received
end Lachesis.Router.Producer.Election
