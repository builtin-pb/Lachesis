import Kernels.FA4SplitContext.SoftFeedBlock
import Kernels.FA4SplitContext.SoftFeedDriver

/-! # Matrix lanes blocked at a probability word

A parity wait can fail only if its requested phase is missing or
the subsequent phase has already completed. In the latter case a
softmax posting proves that the next score was committed. At a wait
of the elected lane that would require a later event of the same lane.
-/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile Exec Ring2
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t : S.Thread}
  {x u i j o k : Nat} {w : Port} {v y : Val} {b : σ.E} {e : H.E}

theorem posted (C : Certified H) (hu : u<2) (law : (plan H x u).Rules H.X)
    (lane : Link.Lane x u t) (which : Probability f t o k) (sent : Post H t o j e) :
    ∃ a, Commit H x u j a := by
  have hw : t.2.2.val<256 := by have := lane.group; omega
  obtain ⟨q,h,_,_⟩ := sent.earlier C lane.launch hw which
  have heard : Take H x u (j+1) q .score := .soft lane rfl h
  obtain ⟨a,offer,_⟩ := ((law.good H.ok q).wait (w:=.score) (m:=j+1) heard).reached
    j (Nat.lt_succ_self _) 0 (by rw [Port.slots]; exact Nat.zero_lt_succ _)
  change Offer _ _ _ _ _ _ .score at offer
  cases offer with
  | commit _ sent => exact ⟨a,sent⟩

theorem scored (C : Certified H) (hu : u<2) (law : (plan H x u).Rules H.X)
    (hw : w≠.score) (full : (plan H x u).Filled w j) :
    ∃ a, Commit H x u j a := by
  obtain ⟨a,offer⟩ := full 0 (by rw [Port.slots]; cases w <;> exact Nat.zero_lt_succ _)
  change Offer _ _ _ _ _ _ _ at offer
  cases offer with
  | commit => contradiction
  | low lane _ sent =>
    exact posted C hu law lane (k:=11) (.inl ⟨rfl,rfl⟩) sent
  | high lane _ won sent =>
    exact posted C hu law lane (k:=17) (.inr ⟨rfl,rfl,won⟩) sent
  | corrected _ seat _ => omega

theorem matrix_halt (C : Certified σ.H) (hu : u<2) (hw : w≠.score)
    (A : Producers σ.H x u) (law : (plan σ.H x u).Rules σ.H.X)
    (wait : σ.X.WaitsAt σ.D b) (blocked : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) 1 (.acc ⟨w.fp x u,Link.listen (j+1) v⟩))
    (sample : ownAt σ.H.runs t i 0 0 = some (.acc ⟨w.fp x u,
      .read (.strong .relaxed .cta) (.test (.parity ((j+1)%2 == 0))) y⟩)) :
    ¬ (plan σ.H x u).Filled w j ∨ ∃ e, Commit σ.H x u (j+1) e := by
  obtain ⟨r,hr⟩ := σ.before_wait wait ev (.inr ⟨rfl,by decide⟩) sample
  have active : ∃ e, σ.H.X.fp e=w.fp x u ∧ σ.H.X.Reads e ∧ σ.H.X.obj e := by
    let q : σ.H.E := r
    have hq : σ.H.X.ev q = .own t (t,i) 0 (.acc ⟨w.fp x u,
      .read (.strong .relaxed .cta) (.test (.parity ((j+1)%2 == 0))) y⟩) := hr
    refine ⟨q,W15.shared_fp hq,?_,?_⟩
    · rw [Exec.Reads,acc?,hq]; rfl
    rw [obj,acc?,hq]; rfl
  obtain ⟨z,hz,word⟩ := isolated σ.frame C hu A (w:=w) (.inr active)
  have hit : ∀ l, σ.X.In b l ↔ σ.H.X.In z l := by
    intro l
    rw [In,In,hz,fp_own ev]
    simp only [Ev.fp,Port.fp,shared,List.map_map]
    rfl
  rcases law.parity_halt σ.H.ok word blocked hit (m:=j+1) rfl ev with ⟨d,eq,lack⟩|late
  · cases Nat.succ.inj eq
    exact .inl lack
  exact .inr (scored C hu law hw late)

theorem leader_lacks (C : Certified σ.H) (hu : u<2) (hw : w≠.score)
    (A : Producers σ.H x u) (law : (plan σ.H x u).Rules σ.H.X)
    (timing : Schedule σ.H x u w) (lane : MatrixLane x t) (won : lead f t=(S.prog.env t).lane)
    (wait : σ.X.WaitsAt σ.D b) (blocked : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) 1 (.acc ⟨w.fp x u,Link.listen (j+1) v⟩))
    (sample : ownAt σ.H.runs t i 0 0 = some (.acc ⟨w.fp x u,
      .read (.strong .relaxed .cta) (.test (.parity ((j+1)%2 == 0))) y⟩))
    (num : Link.sequence σ.H t 1 (w.fp x u) i=j) :
    ¬ (plan σ.H x u).Filled w j := by
  rcases matrix_halt C hu hw A law wait blocked ev sample with lack|⟨e,s,d,raw,q,matrix,yes,count,a⟩
  · exact lack
  obtain ⟨ht,hx,warp⟩ := lane
  obtain ⟨hs,hy,warp'⟩ := matrix
  have same : lead f t = lead f s := by rw [lead,lead,hx,hy,warp,warp']
  have eq := congrArg Fin.val (won.symm.trans (same.trans yes))
  rw [Tile.lane,Tile.lane] at eq
  obtain rfl := Combine.same_thread (t:=t) (u:=s) (ht.trans hs.symm) (hx.trans hy.symm) (by omega)
  have le := (timing ⟨ht,hx,warp⟩ a.issuer le_rfl a.source (by simp)).choose_spec.1.commit
    (by simp [commits,Port.fp,Port.base,Access.signal])
  change number σ.H t (shared x (96+8*u) 8) d ≤ Link.sequence σ.H t 1 (w.fp x u) d at le
  have before : i<d := by
    by_contra! hi
    have small := le.trans (Link.monotone σ.H t 1 (w.fp x u) hi)
    rw [count,num] at small
    omega
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  have later := Prog.po_own ro ev (σ.hp.own_iff.mp a.issuer) (.inl before)
  exact (wait.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ q.property later)).elim

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.leader_lacks
