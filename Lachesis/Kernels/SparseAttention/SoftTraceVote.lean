import Kernels.SparseAttention.SoftTraceSite

/-! # The two any-votes over the 32 heads -/

namespace Lachesis.SparseAttention.Soft
open Front

theorem Site.vote {k : KLaunch} {t : Thread k} {pc i m : Nat} {xs : List Tree.Item}
    {arg result : Bool} {next : Bool → Tree}
    (site : Site xs i m (Tree.vote t pc arg next) (fun x => result = (voteOf .any x.told.ins != 0))) :
    ∃ x, xs[i]? = some x ∧
      x.recd.own[0]?.bind (·[0]?) =
        some (.meet (.meet t.1 (wp t) full m) ⟨pc,arg.toNat⟩ x.told.ins) ∧
      result = (voteOf .any x.told.ins != 0) := by
  obtain ⟨x,hx,h,b⟩ := site
  refine ⟨x,hx,?_,b⟩
  have eq : x.recd = Tree.meetRecord t m pc arg.toNat false true [] true x.told := h.effect
  rw [eq]
  exact Tree.meetRecord_offer ..

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {pc i m : Nat} {xs : List Tree.Item}
  {arg result : Bool} {next : Bool → Tree} {runs : Thread k → List Rec}

theorem Site.offer
    (site : Site xs i m (Tree.vote t pc arg next) (fun x => result = (voteOf .any x.told.ins != 0)))
    (here : ∀ x, xs[i]? = some x → ∃ p : Nat, (runs t)[p]? = some x.recd) :
    ∃ p ins, ownAt runs t p 0 0 =
      some (.meet (.meet t.1 (wp t) full m) ⟨pc,arg.toNat⟩ ins) ∧ result = (voteOf .any ins != 0) := by
  obtain ⟨x,hx,rec,vote⟩ := site.vote
  obtain ⟨p,hp⟩ := here x hx
  refine ⟨p,x.told.ins,?_,vote⟩
  simp only [ownAt,hp,Option.bind_some]
  exact rec

theorem Site.ballot {args : Nat → Bool}
    (site : Site xs i m (Tree.vote t pc arg next) (fun x => result = (voteOf .any x.told.ins != 0)))
    (here : ∀ x, xs[i]? = some x → ∃ p : Nat, (runs t)[p]? = some x.recd)
    (met : (k.prog d).Met runs)
    (lanes : ∀ l : Fin 32, ∃ u p ins, ownAt runs u p 0 0 =
      some (.meet (.meet t.1 (wp t) full m) ⟨pc,(args l.val).toNat⟩ ins) ∧ (env k d u).lane = l) :
    ∃ v : Offers, result = (voteOf .any v != 0) ∧ ∀ l : Fin 32,
      v l = some ⟨pc,(args l.val).toNat⟩ := by
  obtain ⟨p,ins,ev,eq⟩ := site.offer here
  refine ⟨ins,eq,fun l => ?_⟩
  obtain ⟨u,n,a,atLane,lane⟩ := lanes l
  exact (met _ _ _ _ _ _ _ ev _ _).mpr ⟨u,n,0,0,a,atLane,lane⟩

theorem vote_any {v : Offers} {pc : Nat} {arg : Nat → Bool}
    (offers : ∀ l : Fin 32, v l = some ⟨pc,(arg l.val).toNat⟩) :
    (voteOf .any v != 0) = (List.range 32).any arg := by
  rw [Bool.eq_iff_iff,List.any_eq_true]
  constructor
  · intro yes
    by_contra none
    have zero : v.all (·.arg == 0) = true := by
      refine List.all_eq_true.mpr fun l _ => ?_
      have no : arg l.val ≠ true := fun h => none ⟨_,List.mem_range.mpr l.isLt,h⟩
      rw [offers,Bool.eq_false_iff.mpr no]
      rfl
    rw [voteOf,ite_eq_left zero] at yes
    contradiction
  · rintro ⟨i,hi,argi⟩
    have nonzero : v.all (·.arg == 0) ≠ true := by
      intro zero
      let l : Fin 32 := ⟨i,List.mem_range.mp hi⟩
      have miss := List.all_eq_true.mp zero l (List.mem_finRange _)
      rw [offers,show arg l.val = true from argi] at miss
      contradiction
    rw [voteOf,ite_eq_right nonzero]
    rfl

end Lachesis.SparseAttention.Soft
