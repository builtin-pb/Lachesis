import Kernels.FA4SplitContext.MatrixProgressChunk

/-! # Passing a single command or a counted CTA barrier -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
variable {cmd : S.Thread → Entry Location}

theorem Reached.next (R : Reached σ group xs' lo)
    (get : ∀ ⦃t⦄, group t → (xs' t)[lo t]?=some (cmd t))
    (count : ∀ ⦃t⦄, group t → (cmd t).meets=n)
    (yes : ∀ ⦃t⦄, group t → ¬ Pending σ t (xs' t) (lo t)) :
    Reached σ group xs' (fun t => lo t+1) := by
  refine ⟨fun _ ht => (List.getElem?_eq_some_iff.mp (get ht)).1,?_,?_⟩
  · intro t u ht hu hx hw
    rw [List.take_add_one,List.take_add_one,W15.meetings_append,W15.meetings_append,
      R.aligned ht hu hx hw,get ht,get hu]
    simp [meetings,count ht,count hu]
  intro t j ht h
  exact lt_of_le_of_ne (R.runs ht h) (by rintro eq; exact yes ht (eq.symm ▸ h))

theorem Reached.now (R : Reached σ group xs' lo) (T : Team σ group xs') (ht : group t)
    (get : (xs' t)[lo t]?=some y) :
    Pending σ t (xs' t) (lo t) ∨ ∃ j, lo t< j ∧ Prefix σ.H t (xs' t) j := by
  rcases T.lanes ht with ⟨_,fin⟩|⟨j,h⟩
  · exact .inr ⟨_,(List.getElem?_eq_some_iff.mp get).1,fin⟩
  rcases (R.runs ht h).eq_or_lt with eq|lt
  · exact .inl (eq.symm ▸ h)
  exact .inr ⟨j,lt,h.2.1⟩

theorem Reached.bar (R : Reached σ group xs' lo) (T : Team σ group xs')
    {pc n : Nat} {id : S.Thread → BarId} {post : S.Thread → Prop} {full_ : Prop}
    (get : ∀ ⦃t⦄, group t → (xs' t)[lo t]?=some (Prepare.named (S.prog.env t) pc (id t) n true))
    (seen : ∀ ⦃t j⦄, group t → lo t< j → Prefix σ.H t (xs' t) j → post t)
    (held : ∀ ⦃t⦄, group t → Pending σ t (xs' t) (lo t) →
      W15.Joined σ.H t (meetings ((xs' t).take (lo t))) ∧
        (Missing σ.H t (meetings ((xs' t).take (lo t))) ∨ post t ∧ ¬full_))
    (ready : (∀ ⦃t⦄, group t → post t) → full_) :
    Reached σ group xs' (fun t => lo t+1) := by
  have joined {t} (ht : group t) : W15.Joined σ.H t (meetings ((xs' t).take (lo t))) := by
    rcases R.now T ht (get ht) with h|⟨j,lt,pre⟩
    · exact (held ht h).1
    obtain ⟨_,_,_,_,_,_,_,shape,ok,vis⟩ := pre.entry lt (get ht)
    obtain ⟨s,v,_,eq,rfl⟩ := named_done shape ok
    obtain ⟨a,ha⟩ := vis (k:=0) (j:=1) rfl
    rw [←eq]
    exact ⟨a,_,_,_,_,ha⟩
  have stuck {t} (ht : group t) (p : Pending σ t (xs' t) (lo t)) : post t ∧ ¬full_ := by
    refine (held ht p).2.resolve_left ?_
    rintro ⟨v,hv,vx,vw,gap⟩
    have lane := T.warp ht hv vx vw
    rw [←R.aligned lane ht vx vw] at gap
    exact gap (joined lane)
  have all : full_ := by
    apply ready
    intro t ht
    rcases R.now T ht (get ht) with h|⟨j,lt,pre⟩
    · exact (stuck ht h).1
    exact seen ht lt pre
  refine R.next (cmd:=fun t => Prepare.named (S.prog.env t) pc (id t) n true)
    (n:=1) get (fun _ _ => rfl) ?_
  intro t ht p
  exact (stuck ht p).2 all

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
