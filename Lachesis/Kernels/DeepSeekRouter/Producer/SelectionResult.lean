import Kernels.DeepSeekRouter.Producer.Resolved
import Kernels.DeepSeekRouter.Producer.Written

/-! # Output of the completed producer

The selection and normalization proof uses row-local indices. The
handoff to the cluster flattens a row at slot 8*r. -/

namespace Lachesis.Router
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}

private theorem Chosen.eight {k : KLaunch} {r : Nat} {e w f v : Nat → Nat}
    (h : Chosen g k r e w)
    (he : ∀ i < 8, f i = e i) (hw : ∀ i < 8, v i = w i) : Chosen g k r f v := by
  obtain ⟨s,b,z,u,groups,scores,sums,chosen,ids,⟨a,init,steps,last⟩,margin⟩ := h
  have same : (List.range 8).map f = (List.range 8).map e :=
    List.map_congr_left fun i hi => he i (List.mem_range.mp hi)
  refine ⟨s,b,z,u,groups,scores,sums,chosen,by rw [same];exact ids,
    ⟨a,?_,steps,?_⟩,by rw [same];exact margin⟩
  · intro i hi
    by_cases lt : i < 8
    · rw [he _ lt]; exact init i hi
    simpa only [ite_eq_right lt] using init i hi
  · intro i hi
    rw [hw i hi]
    exact last i hi

namespace Producer.Election
open Meet

variable {P : Tracks H}

theorem delivered (E : Election P) (F : Frame H) (C : E.Complete)
    (fresh : H.Fresh) (R : E.SharedRead) :
    ∃ expert weight, E.Delivered expert weight := by
  classical
  have rowReady (r : Nat) (hr : r < rows A.ℓ) :
      ∃ W : Token g A.ℓ S r, E.Traced W ∧ ∃ sums, W.Received sums := by
    obtain ⟨W,h⟩ := E.token hr
    exact ⟨W,h,h.received F C fresh R⟩
  choose W ready using rowReady
  let at_ (f : ∀ {r}, Token g A.ℓ S r → Nat → Nat) (r j : Nat) :=
    if h : r < rows A.ℓ then f (W r h) j else 0
  let linear (f : ∀ {r}, Token g A.ℓ S r → Nat → Nat) (i : Nat) := at_ f (i/8) (i%8)
  have atRow (f : ∀ {r}, Token g A.ℓ S r → Nat → Nat) (r : Nat) (hr : r < rows A.ℓ)
      (i : Nat) (hi : i < 8) : linear f (8*r+i) = f (W r hr) i := by
    have div : (8*r+i)/8 = r := by omega
    unfold linear
    rw [div,show (8*r+i)%8=i by omega]
    simp only [at_,dite_eq_left hr]
  refine ⟨linear Token.expert,linear Token.weight,?_,?_,?_,C.scratch⟩
  · intro r hr reg
    obtain ⟨_,h⟩ := (ready r hr).2
    exact (h.chosen reg).eight (atRow Token.expert _ hr) (atRow Token.weight _ hr)
  · intro r hr
    obtain ⟨_,h⟩ := (ready r hr).2
    rcases h.padding with valid|pad
    · left;intro i hi;rw [atRow Token.expert _ hr _ hi];exact valid i hi
    right;intro i hi;rw [atRow Token.expert _ hr _ hi];exact pad i hi
  intro i hi
  have hr : i/8 < rows A.ℓ := by omega
  have hj : i%8 < 8 := by omega
  obtain ⟨traced,_,h⟩ := ready _ hr
  have ok : (W _ hr).expert (i%8) ≤ 256 := h.padding.elim
    (fun valid => (valid _ hj).le) (fun pad => (pad _ hj).le)
  have out := traced.records C hj ok
  rw [show 8*(i/8)+i%8=i by omega] at out
  simpa only [linear,at_,dite_eq_left hr] using out

#print axioms delivered

end Producer.Election
end Lachesis.Router
