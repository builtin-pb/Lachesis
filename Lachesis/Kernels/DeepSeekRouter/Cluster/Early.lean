import Kernels.DeepSeekRouter.Cluster.HeadWrites
import Kernels.DeepSeekRouter.Cells
import Kernels.DeepSeekRouter.Global

/-! # Stores visible in the issued part of a walk

Before publication each lane can only write the weight of its own
slot. Shared writes cannot contribute any global bytes. -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j k m l n val val' : Nat} {a b : H.E}
    {ls ls' : List Location} {sem sem' : Strength Wr}

def Seen (H : History g S A B) (t : S.Thread) (events : Events) : Prop :=
  ∀ ⦃e i k ls sem val⦄,
    H.X.ev e = .own t (t,i) k (.acc ⟨ls,.write sem val⟩) →
    ∃ r, (i,r) ∈ events ∧ (H.runs t)[i]? = some r

theorem Seen.hit {events : Events} (seen : Seen H t events)
    (ev : H.X.ev a = .own t (t,i) k (.acc ⟨ls,.write sem val⟩))
    (read : ownAt H.runs t i k l = some (.acc ⟨ls,.write sem val⟩)) :
    ∃ r, (i,r) ∈ events ∧
      (r.own[k]?).bind (·[l]?) = some (.acc ⟨ls,.write sem val⟩) := by
  obtain ⟨r,step,h⟩ := seen ev
  exact ⟨r,step,by simpa only [ownAt,h,Option.bind_some] using read⟩

theorem global_ne_word
    (ev : H.X.ev a = .own t (t,i) k (.acc ⟨ls,.write sem val⟩))
    (gl : ∃ l, H.X.In a l ∧ H.X.space l = .global)
    {r : Region} {c p : Nat} (eq : ls = r.word c p) : False := by
  subst ls
  obtain ⟨l,h,space⟩ := gl
  rw [Exec.In,Region.fp ev] at h
  have := Region.space H h
  rw [this] at space
  contradiction

theorem slot_inj (H : History g S A B) (ht : t.1.val = 1) (hu : u.1.val = 1)
    (h : slot t = slot u) : t = u := by
  obtain ⟨_,h₁,h₂⟩ := slot_bound H ht
  rw [h,(slot_bound H hu).2.1] at h₁
  rw [h,(slot_bound H hu).2.2] at h₂
  exact thread_ext (ht.trans hu.symm) h₁.symm h₂.symm

private theorem early_step
    {v w : Told} {d : Contribution}
    (seen : Seen H t (headEvents t A.ℓ v w d))
    (ev : H.X.ev a = .own t (t,i) k (.acc ⟨ls,.write sem val⟩))
    (read : ownAt H.runs t i k l = some (.acc ⟨ls,.write sem val⟩))
    (gl : ∃ l, H.X.In a l ∧ H.X.space l = .global) :
    k = 0 ∧ l = 0 ∧ i = d.afterAtom+2 ∧ slot t < Arr.weight.length A.ℓ ∧
      H.X.fp a = spanBytes A.ℓ .weight (2*slot t) 2 := by
  obtain ⟨r,step,hit⟩ := seen.hit ev read
  obtain ⟨hk,hl,_,⟨_,eq,_⟩|⟨act,hi,eq,_⟩⟩ := head_write step hit
  · exact (global_ne_word ev gl eq).elim
  subst ls
  exact ⟨hk,hl,hi,act,H.array_fp
    (by change 2*slot t+2 ≤ 2*(8*rows A.ℓ); omega) ev⟩

theorem global_of_span {x : Arr} {o p : Nat}
    (fp : H.X.fp a = spanBytes A.ℓ x o p) {loc : Location}
    (ha : H.X.In a loc) (hb : H.X.In b loc) :
    ∃ l, H.X.In b l ∧ H.X.space l = .global := by
  rw [Exec.In,fp] at ha
  obtain ⟨_,_,rfl⟩ := mem_span.mp ha
  exact ⟨_,hb,H.global_space _⟩

theorem early_eq (H : History g S A B)
    (seen : ∀ t : S.Thread, t.1.val = 1 → ∃ v w d, Seen H t (headEvents t A.ℓ v w d))
    {a b : H.E} (ht : t.1.val = 1) (hu : u.1.val = 1)
    (ha : H.X.ev a = .own t (t,i) k (.acc ⟨ls,.write sem val⟩))
    (hb : H.X.ev b = .own u (u,j) m (.acc ⟨ls',.write sem' val'⟩))
    (gl : ∃ l, H.X.In a l ∧ H.X.space l = .global)
    (ov : H.X.Overlap a b) : a = b := by
  classical
  choose v w d h using seen
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,l,eq,an,ar⟩ := Prog.own_name hn ha
  obtain ⟨_,n,eq',bn,br⟩ := Prog.own_name hn hb
  cases (Prod.mk.inj eq).2
  cases (Prod.mk.inj eq').2
  obtain ⟨rfl,rfl,hi,st,fa⟩ := early_step (h t ht) ha ar gl
  obtain ⟨loc,la,lb⟩ := ov
  obtain ⟨rfl,rfl,hj,su,fb⟩ := early_step (h u hu) hb br (global_of_span fa la lb)
  rw [Exec.In,fa] at la
  rw [Exec.In,fb] at lb
  have same := (H.same_cell st su la lb).2
  obtain rfl := slot_inj H ht hu same
  rw [hi] at an
  rw [hj] at bn
  exact inj (an.trans bn.symm)

end Lachesis.Router.Cluster
#print axioms Lachesis.Router.Cluster.early_eq
