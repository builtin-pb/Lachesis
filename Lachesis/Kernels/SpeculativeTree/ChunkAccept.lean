import Kernels.SpeculativeTree.ChunkLanes
import Kernels.SpeculativeTree.Shape
import Kernels.MoeDispatch.Meet.Accept
import Proofs.Kit.Warp.Count

/-! # A compatible meeting in the two wide grids cannot fail

For a shuffle the post-state can be missing even when all offers
agree. Its wait, however, has already counted all thirty-two lanes. -/

namespace Lachesis.SpeculativeTree
open Front Warp

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {i : Nat}

theorem History.peers (H : History S programs n calls) (t : S.Thread) :
    (S.prog.env t).peers full = 32 := by
  have mult : S.launches[t.1].ℓ.nthreads % 32 = 0 := by
    unfold KLaunch.nthreads
    have : t.1.val%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases h : t.1.val%3
    · rw [(H.walk_shape h).2.1]; rfl
    · rw [(H.chunk_shape h).2.1]; rfl
    · rw [(H.final_shape h).2.1]; rfl
  have he : (S.prog.env t).peers = ((S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2).peers := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [he]
  exact Warp.peers mult _

namespace Meet
export Dispatch.Meet (Compatible IsBar)
variable {s z : TState Reg} {r : Record} {l : Location} {o : Offer} {ins : Offers}

private theorem warp {op : Instr Reg} {x : Nat} {ord : Bool} {u : Told}
    {c : Pick} {post : Option (TState Reg)}
    (present : H.Present t) (hr : (H.runs t)[i]? = some r)
    (hit : (r.own[0]?).bind (·[0]?) = some (.meet l o ins))
    (loc : l = (S.prog.env t).meet full s.meets)
    (ok : MeetOk s ins = true)
    (step : meetStep (S.prog.env t) s op x ord u c [] post = some (r,z))
    (ready : (∀ q, (u.ins q).isSome) → post.isSome) : r.fails = false := by
  obtain ⟨_,he,_⟩ := meetStep_read step
  have entry : (S.prog.env t).meet (op.maskAt (S.prog.env t) s) s.meets = l ∧ u.ins = ins := by
    rw [← he] at hit
    cases test : MeetOk s u.ins <;> cases post <;>
      simp [test,StepOut.fail,syncEvs,meetEv] at hit <;> exact ⟨hit.1, hit.2.2⟩
  obtain ⟨eq,rfl⟩ := entry
  have mask := eq.trans loc
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at mask
  simp only [ok, Bool.and_self, ↓reduceIte, List.append_nil] at he
  cases post with
  | some _ => rw [← he]; rfl
  | none =>
    have hw : ownAt H.runs t i 1 0 = some (.acc
        ⟨[l],.read (if ord then .strong .acquire .cta else .weak)
          (.wait (.reached 32)) (u.own 1)⟩) := by
      rw [ownAt,hr,← he]
      simp only [StepOut.fail,syncEvs,mask.2.2.2.1,H.peers,loc]
      rfl
    obtain ⟨e,ev⟩ := present hw
    rw [loc] at ev
    have offer : ownAt H.runs t i 0 0 = some (.meet l o u.ins) := by
      rw [ownAt,hr]; exact hit
    apply False.elim
    apply Bool.false_ne_true
    apply ready
    intro q
    obtain ⟨a,_,b,_,_,x,y,_,_,_,lane,-,ho⟩ := H.lane_joined ev q
    rw [← loc] at ho
    have lane' : (S.prog.env a).lane = q := Fin.ext (by simpa [Env.lane,History.env_tid] using lane)
    rw [(H.issued.2.1 t i 0 0 _ o u.ins offer q x).mpr ⟨a,b,0,0,y,ho,lane'⟩]
    rfl

theorem unfailed {pc : Nat}
    (present : H.Present t) (hr : (H.runs t)[i]? = some r)
    (hit : (r.own[0]?).bind (·[0]?) = some (.meet l o ins))
    (v : Valid (S.prog.env t) s r z)
    (loc : l = (S.prog.env t).meet full s.meets)
    (exp : Compatible (S := S) t pc o)
    (agree : ∀ i x, ins i = some x → Compatible (S := S) t pc x) : r.fails = false := by
  obtain ⟨g,op,ln,facts⟩ := stepFacts v
  obtain ⟨mask,on_,_,site,_,_⟩ := facts.meet l o ins ⟨0,0,hit⟩
  have pos := site.symm.trans exp.1
  have ok : MeetOk s ins = true :=
    Dispatch.all_offers fun i x hx => beq_iff_eq.mpr ((agree _ _ hx).1.trans pos.symm)
  rw [Valid,ln] at v
  obtain ⟨u,c,step⟩ := v
  simp only [Lachesis.step,on_,Option.bind_eq_bind,Option.bind_some,↓reduceIte] at step
  rcases line H ln with same|ordinary|extra
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have hb : IsBar (S := S) t pc := by rw [IsBar,← pos]; exact ln
    have good : ArgOk 0 ins = true :=
      Dispatch.all_offers fun i x hx => beq_iff_eq.mpr ((agree _ _ hx).2 hb)
    rw [Dispatch.Bar.step] at step
    split at step
    · cases step; rfl
    next no =>
      cases step
      simp [Dispatch.Bar.failed] at hit
      rw [hit.2.2,ok,good] at no
      contradiction
  · cases op <;> try contradiction
    case shfl =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
      obtain ⟨_,_,_,_,_,_,step⟩ := step
      exact warp present hr hit loc ok step (fun h => by rw [Option.isSome_map]; exact h _)
    case vote =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
      obtain ⟨_,_,step⟩ := step
      exact warp present hr hit loc ok step (fun _ => rfl)
    case barWarp =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
      obtain ⟨_,_,_,_,step⟩ := step
      exact warp present hr hit loc ok step (fun _ => rfl)
  cases op <;> cases extra
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,step⟩ := step
  exact warp present hr hit loc ok step (fun _ => rfl)

end Meet
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.Meet.unfailed
