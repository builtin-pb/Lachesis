import Kernels.DeepSeekRouter.Producer.Receive
import Kernels.DeepSeekRouter.Producer.Complete

/-! # Producer rows and shared publication -/

namespace Lachesis.Router.Producer
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {E : Election P} {r i : Nat} {W : Token g A.ℓ S r}

theorem exists_lane (H : History g S A B) (hr : r < rows A.ℓ) (hi : i < 256) :
    ∃ t : S.Thread, t.1.val = 0 ∧ row t = r ∧ tid t = i := by
  let k : Fin S.launches.length := ⟨0,by rw [H.launches]; simp⟩
  have eq : S.launches[k] = A := by
    exact Option.some.inj ((List.getElem?_eq_getElem k.isLt).symm.trans
      (by change S.launches[0]? = some A; rw [H.launches];rfl))
  have rowOK : r < S.launches[k].ℓ.nctas := by
    rw [eq,KLaunch.nctas,H.contract.main.1]
    simpa [PTX.vol] using hr
  have tidOK : i < S.launches[k].ℓ.nthreads := by
    rw [eq,KLaunch.nthreads,(H.contract.blocks A (by simp)).1]
    exact hi
  exact ⟨⟨k,⟨r,rowOK⟩,⟨i,tidOK⟩⟩,rfl,rfl,rfl⟩

def Election.Traced (E : Election P) (W : Token g A.ℓ S r) : Prop :=
  ∀ i (hi : i < 256), W.d i = E.laneTrace (W.lane i) (W.producer i hi)

theorem Election.token (E : Election P) (hr : r < rows A.ℓ) :
    ∃ W : Token g A.ℓ S r, E.Traced W := by
  choose t h using fun i : Nat => exists_lane H hr (Nat.mod_lt i (by decide : 0 < 256))
  exact ⟨⟨t,fun i => E.laneTrace (t i) (h i).1,fun i _ => (h i).1,
    fun i _ => (h i).2.1,fun i hi => (h i).2.2.trans (Nat.mod_eq_of_lt hi)⟩,fun _ _ => rfl⟩

def Token.Leaders (W : Token g A.ℓ S r) (sums : Nat → Nat) : Prop :=
  ∀ j < 8, ∃ i < 256, i/32 = j ∧ isLeader (W.lane i) ∧ (W.d i).phase.sum = sums j

theorem Token.leaders (H : History g S A B) (W : Token g A.ℓ S r) : ∃ sums, W.Leaders sums := by
  let q (j : Nat) := leader (W.lane (j*32))
  refine ⟨fun j => (W.d (j*32+(q j).val)).phase.sum,?_⟩
  intro j hj
  let a := j*32
  let b := j*32+(q j).val
  have hb : b < 256 := by unfold b;omega
  have ha : a < 256 := by unfold a;omega
  have div : b/32 = j := by unfold b;omega
  refine ⟨b,hb,div,?_,rfl⟩
  have equal : leader (W.lane b) = q j := by
    change leader (W.lane b) = leader (W.lane a)
    unfold leader group
    rw [first H (W.producer _ hb),first H (W.producer _ ha),W.cta b hb,W.cta a ha,
      W.thread b hb,W.thread a ha,div,show a/32=j by unfold a;omega]
  rw [isLeader,equal,Producer.lane,W.thread b hb]
  unfold b
  omega

theorem Token.posted {sums : Nat → Nat} (leaders : W.Leaders sums)
    {n : Nat} (hn : n < 520) :
    ∃ i < 256, ∃ j, Publish (W.d i) j n (W.published sums n) ∧
      (j,write (sharedWord (S:=S) (W.lane i) n) (W.published sums n)) ∈ (W.d i).events ∧
      W.published sums n < 2^32 := by
  by_cases h : n < 256
  · rw [published,ite_eq_left h]
    have p : Publish (W.d n) _ (tid (W.lane n)) (W.value n) := .raw
    have e := (W.d n).has_raw
    rw [W.thread n h] at p e
    exact ⟨n,h,_,p,e,(W.d n).phase.scores.valueBound⟩
  rw [published,ite_eq_right h]
  by_cases k : n < 512
  · rw [ite_eq_left k]
    have hi : n-256 < 256 := by omega
    have p : Publish (W.d (n-256)) _ (256+tid (W.lane (n-256))) (W.score (n-256)) := .score
    have e := (W.d (n-256)).has_score
    rw [W.thread _ hi,show 256+(n-256)=n by omega] at p e
    exact ⟨_,hi,_,p,e,(W.d (n-256)).phase.scores.scoreBound⟩
  rw [ite_eq_right k]
  obtain ⟨i,hi,hg,hl,eq⟩ := leaders (n-512) (by omega)
  rw [← eq]
  have p : Publish (W.d i) _ (512+group (W.lane i)) (W.d i).phase.sum := .sum hl
  have e := (W.d i).has_sum hl
  rw [group,W.thread i hi,hg,show 512+(n-512)=n by omega] at p e
  exact ⟨i,hi,_,p,e,AluOp.gives_f32_lt ((W.d i).phase.plus hl)⟩

theorem Election.Traced.shared (T : E.Traced W) (C : E.Complete) (R : E.SharedRead)
    {sums : Nat → Nat} (leaders : W.Leaders sums) :
    ∀ i < 32, ∀ j n v, (W.d i).meetAt 6 < j → n < 520 →
      (j,read (sharedWord (S:=S) (W.lane i) n) v) ∈ (W.d i).events →
        v = .num (W.published sums n) := by
  intro i hi j n v after hn mem
  obtain ⟨p,hp,k,pub,post,lt⟩ := Token.posted leaders hn
  have lo : i < 256 := by omega
  rw [T _ lo] at after mem
  rw [T _ hp] at pub post
  obtain ⟨⟨_,wr⟩,_⟩ := C.seen (W.producer _ hp) post
  obtain ⟨⟨_,rd⟩,_⟩ := C.seen (W.producer _ lo) mem
  exact R (W.producer _ hp) (W.producer _ lo) ((W.cta p hp).trans (W.cta i lo).symm)
    pub after wr rd lt

end Lachesis.Router.Producer
