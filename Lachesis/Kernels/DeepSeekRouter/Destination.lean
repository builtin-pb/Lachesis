import Kernels.DeepSeekRouter.Geometry
import Kernels.DeepSeekRouter.Kinds
import Kernels.DeepSeekRouter.Global

/-! # Each producer output has one writer -/

namespace Lachesis.Router.Producer
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {t u : S.Thread}
    {i j o p n m v w : Nat} {x y : Arr} {d : Trace g A.ℓ t} {b : Trace g A.ℓ u}
    {l : Location}

theorem Emission.bound (e : Emission d i x o n v)
    (H : History g S A B) (ht : t.1.val = 0) : o+n ≤ x.bytes g A.ℓ := by
  have r := (limits H ht).1
  cases e <;> simp only [Arr.bytes,Arr.width,Arr.length,out] <;> omega

theorem Emission.output (e : Emission d i x o n v) :
    x = .scratch ∨ x = .packed ∨ x = .weight := by cases e <;> simp

theorem Emission.owner (H : History g S A B) (ht : t.1.val = 0) (hu : u.1.val = 0)
    (e : Emission d i x o n v) (f : Emission b j y p m w)
    (hl : l ∈ spanBytes A.ℓ x o n) (hm : l ∈ spanBytes A.ℓ y p m) :
    t = u ∧ o = p := by
  obtain ⟨rfl,lt,gt⟩ := H.overlap (e.bound H ht) (f.bound H hu) hl hm
  obtain ⟨tr,tt⟩ := limits H ht
  obtain ⟨ur,ut⟩ := limits H hu
  have eq : t.1 = u.1 := Fin.ext (ht.trans hu.symm)
  cases e <;> cases f <;> simp only [out,slot,lane,group] at *
  all_goals first | omega | exact ⟨thread_ext (congrArg Fin.val eq) (by change row t = row u; omega) (by change tid t = tid u; omega),by omega⟩

theorem Emission.same (e : Emission d i x o n v) (f : Emission d j x o m w) :
    i = j ∧ n = m ∧ v = w := by
  -- Compare offsets as numbers before identifying the dependent traces.
  generalize ho : o = p at f
  cases e <;> cases f <;> first | exact ⟨rfl,rfl,rfl⟩ | omega

theorem Publish.before (e : Publish d i n v) : i < d.meetAt 6 := by
  obtain ⟨_,_,h,lead⟩ := d.before_barrier
  cases e with
  | raw => omega
  | score => exact h
  | sum l => exact lead l

theorem Publish.owner (H : History g S A B) (ht : t.1.val = 0) (hu : u.1.val = 0)
    (e : Publish d i n v) (f : Publish b j m w)
    (hl : l ∈ sharedWord (S:=S) t n) (hm : l ∈ sharedWord (S:=S) u m) : t = u ∧ n = m := by
  obtain ⟨launch,cta,idx⟩ := shared_inj H ht hl hm
  refine ⟨?_,idx⟩
  have tt := (limits H ht).2
  have ut := (limits H hu).2
  cases e <;> cases f <;> try simp only [group] at idx
  all_goals
    first | omega | exact thread_ext (congrArg Fin.val launch) cta (by change tid t = tid u; omega) |
      exact leader_eq launch cta (by unfold group; omega) (by assumption) (by assumption)

theorem Publish.same (H : History g S A B) (ht : t.1.val = 0)
    (e : Publish d i n v) (f : Publish d j m w) (eq : n = m) : i = j ∧ v = w := by
  have tt := (limits H ht).2
  cases e <;> cases f <;> try simp only [group] at eq
  all_goals first | exact ⟨rfl,rfl⟩ | omega

end Lachesis.Router.Producer
