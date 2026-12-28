import Kernels.FA4SplitContext.MatrixRoomOrder
import Kernels.FA4SplitContext.MatrixRoomOwner
import Kernels.FA4SplitContext.CombineForecast

/-! # At a pending allocation the restricted history has no allocator writes -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Room
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {u : Told} {v : Pick} {x i j k m n d pc : Nat}
  {r : Record} {op : Instr Reg}
open Exec
variable {σ : Stall c S p f a} {b : σ.E} {w : Val} {a' : Access Location Empty .thread}

private theorem same {arg : Nat} {tail : List (List (Ev Location))}
    (own : r.own = syncEvs (S.prog.env t) s full arg false u ++ [ask x d w] :: tail)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc a')) (mem : word x ∈ a'.fp) (le : k ≤ 2) :
    k = 2 ∧ j = 0 := by
  rw [own] at hit
  interval_cases k
  · rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
    subst a'
    simp [word,History.meet] at mem
  · cases j <;> simp [syncEvs] at hit
    subst a'
    simp [word,History.meet] at mem
  cases j
  · exact ⟨rfl,rfl⟩
  simp [syncEvs] at hit

set_option maxHeartbeats 900000 in
theorem fresh (ht : t.1.val = 1) (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,i) k (ask t.2.1.val d w)) :
    ∀ e, σ.H.X.Writes e → σ.H.X.In e (word t.2.1.val) → σ.H.X.IsInit e := by
  obtain ⟨name,inj,_,hn,ro,_⟩ := σ.hx.upTo
  obtain ⟨i',j,eq,hb,raw⟩ := Prog.own_name hn ev
  cases eq
  change ownAt σ.H.runs t i _ _ = _ at raw
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
  obtain ⟨_,run⟩ := σ.H.issued.1 t
  obtain ⟨_,_,_,next,_⟩ := Dispatch.issues_at run hr
  obtain ⟨_,rfl,rfl,s,arg,u,tail,own⟩ := (issued σ.H ht next).request hit
  obtain ⟨post,hpost⟩ := σ.before_wait wait.1 ev (m:=i) (n:=0) (j:=0)
    (y:=meetEv (S.prog.env t) s full arg u.ins) (.inr ⟨rfl,by decide⟩) (by
      change ownAt σ.H.runs t i _ _ = _
      rw [ownAt,hr,Option.bind_some,own]
      rfl)
  have lead := (owner σ.frame ht hpost hr hit (x:=t.2.1.val) (.head _)).2
  intro e wr hl
  by_contra ni
  obtain ⟨t',m,n,a',launch,cta,lane,he,mem⟩ := existing σ.frame ni hl wr
  have sameT := Combine.same_thread (launch.trans ht.symm) cta.symm (lane.trans lead.symm)
  subst t'
  have seen := σ.hp.own_iff.mp he
  have bound : ¬ (i < m ∨ i = m ∧ 2 < n) := fun h =>
    wait.1.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ e.property
      (Prog.po_own ro ev seen h))
  obtain ⟨_,j,eq,hname,raw'⟩ := Prog.own_name hn seen
  cases eq
  change ownAt σ.H.runs t m _ _ = _ at raw'
  rcases (le_of_not_gt (fun h => bound (.inl h))).eq_or_lt with rfl|early
  · rw [ownAt,hr,Option.bind_some] at raw'
    obtain ⟨rfl,rfl⟩ := same own raw' mem (le_of_not_gt (fun h => bound (.inr ⟨rfl,h⟩)))
    have eq := inj (hb.trans hname.symm)
    exact wait.1.1 (eq.symm ▸ e.property)
  obtain ⟨_,hr',hit'⟩ := Option.bind_eq_some_iff.mp raw'
  exact first σ.H ht hr hit hr' hit' mem early

end Lachesis.FA4SplitContext.Tile.Matrix.Room
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.fresh
