import Proofs.Kit.Barriers.Trace.Blocks

/-! # Starting a whole-warp chart from the decoded launch -/

namespace Lachesis.Flow.Barriers

open Front

def singleShared (d : KDecoded) : Option (String × Nat) :=
  match d.V.vars.filter (·.space == .shared) with
  | [x] => some (x.name,x.base)
  | _ => none

theorem shared_of {d : KDecoded} {v : String} {base : Nat}
    (h : singleShared d = some (v,base)) (n : Nat) :
    ∃ bytes align init, (d.vars n).vars.filter (·.space == .shared) =
      [⟨v,.shared,base,bytes,align,init⟩] := by
  let resize (x : Var) :=
    if x.space = .shared ∧ d.ext = some x.name then { x with size := n } else x
  have filt (xs : List Var) : (xs.map resize).filter (·.space == .shared) =
      (xs.filter (·.space == .shared)).map resize := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have he : (resize x).space = x.space := by unfold resize; split <;> rfl
      simp only [List.map_cons,List.filter_cons,he,ih]
      split <;> rfl
  change ∃ _ _ _, (d.V.vars.map resize).filter (·.space == .shared) = _
  rw [filt]
  unfold singleShared at h
  split at h
  · rename_i x he
    have hs : x.space = .shared := beq_iff_eq.mp
      (List.mem_filter.mp (show x ∈ d.V.vars.filter (·.space == .shared) from by simp [he])).2
    cases h
    rw [he,List.map_singleton]
    unfold resize
    split <;> exact ⟨_,_,_,by rw [← hs]⟩
  · contradiction

theorem starts_tid {d : KDecoded} {ℓ : KLaunch} {r : Nat}
    (one : ℓ.block.2 = (1,1)) (tid : d.sregs[r]? = some (.tid .x))
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    Arrives (fun _ => 0) ((ℓ.prog d).env t).start ⟨0,[(r,t.2.val)]⟩ := by
  refine ⟨rfl,resume_holds ?_⟩
  intro a b h
  simp only [List.mem_singleton,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  change d.sregs[_]?.map (sregOf (ℓ.clusters) ℓ.block ℓ.gridid t.1 ((ℓ.prog d).env t)) = _
  rw [tid]
  change some (t.2.val % ℓ.block.1) = _
  have size : ℓ.nthreads = ℓ.block.1 := by simp [KLaunch.nthreads,one]
  rw [Nat.mod_eq_of_lt (t.2.isLt.trans_eq size)]

/-- One-dimensional launch with an entry register populated by tid.x.
The chart does not depend on the register chosen by the decoder. -/
theorem Blocks.of_tid {Q : Type} {s : Description Q} {v : String} {last : Q}
    {d : KDecoded} {ℓ : KLaunch} {base r : Nat}
    (shape : ℓ.cluster = (1,1,1) ∧ d.paired = false)
    (tid : d.sregs[r]? = some (.tid .x)) (array : singleShared d = some (v,base))
    (block : ℓ.block = (32*s.crew.roles,1,1)) (roles : 0 < s.crew.roles)
    (width : ∀ a, a < s.crew.roles → s.crew.size a = 32)
    (entry : ∀ a i b, let l := s.crew.lane a i b
      l.inp.elected = b ∧ l.inp.blockSize = 32*s.crew.roles ∧ l.inp.window = 0 ∧
      l.inp.base = base ∧ l.start = ⟨0,[(r,32*a+i)]⟩ ∧
      l.last s.sketch.start = false ∧ l.last last) :
    Blocks s d ℓ v last := by
  have n : ℓ.nthreads = 32*s.crew.roles := by simp [KLaunch.nthreads,block]
  have y : ℓ.block.2 = (1,1) := by rw [block]
  refine ⟨shape.1,shape.2,.inl y,by omega,n,width,?_⟩
  intro win t
  let a := t.2.val/32
  let i := t.2.val%32
  obtain ⟨el,size,window,addr,seed,first,final⟩ := entry a i (i == (win t.1 a).val)
  refine ⟨el,size.trans n.symm,window.trans ?_,shared_of (addr.symm ▸ array) ℓ.dyn,?_,first,final⟩
  · exact (KLaunch.window_one shape.1 _ _ _).symm
  · unfold Crew.memberAt
    change Arrives _ _ (s.crew.lane a i _).start
    rw [seed,show 32*a+i = t.2.val from Nat.div_add_mod ..]
    exact starts_tid y tid t

end Lachesis.Flow.Barriers
