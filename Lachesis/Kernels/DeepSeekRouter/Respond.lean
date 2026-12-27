import Kernels.DeepSeekRouter.Demand
import Kernels.DeepSeekRouter.Cluster.ExactScan
import Kernels.DeepSeekRouter.Cluster.SurveyData

/-! # Completing the scan with the requested responses

Each request has a legal reply. Thus the preference on a track forces
the exact word at every histogram, vector and cursor read. -/

namespace Lachesis.Router.Cluster.Demand
open Front Lachesis.Flow Meet
open AllReduce (VectorRead)

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
  {t : S.Thread} {k : KLaunch} {V : Values k} {w : VectorRead}
  {s : Sheet} {o i : Nat}

theorem meetings (t : S.Thread) (V : Values k) : Meetings (S:=S) t (Demand V t) :=
  ⟨⟨fun _ _ => barrier _ _ _ _,fun _ _ _ => release _ _ _ _ _,fun _ _ _ => acquire _ _ _ _ _⟩,
   fun n _ x => ⟨_,offer V t n x⟩,
   quiet (Intake.later (Named.ballot _ _ _ _ _).first (by decide))
     (Named.ballot _ _ _ _ _) (.inr (.inl (by decide)))⟩

def vectorTold (V : Values k) (o : Nat) : Told :=
  {Told.all with own := fun i => .num (V.scanValue ((o+i)*32+31) 5)}

theorem element (t : S.Thread) (o : Nat) (u : Told) (hi : i < 4) :
    ((readVec (scanVec t o) .weak u).own[0]?).bind (·[i]?) =
      some (.acc ⟨Region.scan.word (rank t) (o+i), .read .weak .ret (u.own i)⟩) := by
  interval_cases i <;> rfl

theorem vector (V : Values k) (t : S.Thread) (o : Nat) :
    Follows (S:=S) t.1 (Demand V t)
      (readVec (scanVec t o) .weak (vectorTold V o)) := by
  have size : ((readVec (scanVec t o) .weak (vectorTold V o)).own[0]?).map List.length = some 4 := rfl
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_⟩
  · intro _ _ _ _ _ _ _ eq; rw [eq] at size; cases size
  · intro _ _ _ eq; rw [eq] at size; cases size
  · intro _ _ _ _ _ _ _ _ eq; rw [eq] at size; cases size
  · intro _ eq; rw [eq,exchange] at size; split at size <;> cases size
  · intro i a c p v hit
    have hi : i < 4 := by
      obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
      rw [hs] at size
      exact (List.getElem?_eq_some_iff.mp hx).1.trans_eq (Option.some.inj size)
    obtain ⟨fp,op⟩ := Access.mk.inj (Ev.acc.inj
      (Option.some.inj ((element t o (vectorTold V o) hi).symm.trans hit)))
    obtain ⟨rfl,rfl,rfl⟩ := Region.word_eq.mp fp
    exact (Op.read.inj op).2.2.symm
  · intro _ _ _ _ eq; rw [eq,exchange] at size; split at size <;> cases size

theorem reply (pr : PreferredVec t (Follows (S:=S) t.1 (Demand V t)) o w) (hi : i < 4) :
    w.told.own i = .num (V.scanValue ((o+i)*32+31) 5) :=
  (pr ⟨_,vector V t o⟩).2.2.shared i _ _ _ _ (element t o _ hi)

theorem exact_scan (H : History g S A B) (ht : t.1.val = 1) {V : Values A.ℓ}
    (ok : s.Good t A.ℓ (Demand V t)) : s.Exact t V := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    unfold Sheet.hist histograms obtained
    split
    · exact (V.empty _ hr _ (limits H ht).2 ‹_›).symm
    have fit := V.hist_bound hr (limits H ht).2
    have tok := H.contract.tokens
    exact preferred (ok.1 r hr (by omega)) (by change V.hist r (tid t) < 2^32; omega)
  · intro n hn
    exact (ok.2.1 n hn).1.shot n hn _ _ rfl
  · intro j hj
    have small := V.scan_small H.contract (show j*32+31 < 256 by omega) 5
    unfold Sheet.warps warpSums VectorRead.get AllReduce.reply
    split
    · rw [reply ok.2.2.1 (by omega),Nat.zero_add,Val.loaded,Nat.mod_eq_of_lt small]
    rw [reply ok.2.2.2 (by omega),Nat.add_sub_of_le (by omega : 4 ≤ j),Val.loaded,
      Nat.mod_eq_of_lt small]

theorem base_bound (c : Call g A B) (V : Values A.ℓ) {r e : Nat} (hr : r < 8) (he : e < 256) :
    V.base r e < 2^32 := by
  have a := V.rank_bound hr.le he
  have b := V.count_bound e
  have q := (V.up_bound he.le).trans (room c)
  have w := (tactic_bounds c).2
  have n := c.tokens
  have mul := Nat.mul_le_mul q w
  unfold Values.base first
  omega

end Lachesis.Router.Cluster.Demand
