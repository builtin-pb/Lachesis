import Kernels.DeepSeekRouter.Sync.Reached

/-! # If a wait is blocked, a thread in its grid is less advanced

A warp waiter needs only its peers at the same warp slot.
A CTA waiter needs all of its block's releases of that ordinal.
A cluster waiter needs an earlier slot in every lane. -/

namespace Lachesis.Router.Stall
open Front Exec Meet

variable {g : Gate} {S : Launches} {A B : Launched} (σ : Stall g S A B)
    {t : S.Thread} {test : Record → Prop} {P : σ.H.Prefix t test}
    {i k m pc x d : Nat} {v : Told} {b : σ.E} {y : Ev Location}

def Halt (σ : Stall g S A B) (t : S.Thread) : Prop :=
  ∃ r, σ.H.Reached t r ∧
    ¬∀ u : S.Thread, u.1.val = t.1.val → σ.H.Reached u r

structure Progress (σ : Stall g S A B) (t : S.Thread) (m : Nat) : Prop where
  width : m < limit t
  earlier : ∀ n < m, σ.H.Heard t n ∧ σ.H.SentTail t n
  current : σ.H.Heard t m

theorem progress (wait : σ.X.WaitsAt σ.D b) (ev : σ.X.ev b = .own t (t,i) k y)
    (slot : Visit P i m pc x v) (hi : i ≤ P.cut) (hm : m < limit t)
    (all : ∀ n < m, Mark P n (tailAt t n)) (now : σ.H.Heard t m) : σ.Progress t m := by
  refine ⟨hm,?_,now⟩
  intro n lt
  obtain ⟨j,q,z,w,prev,shape⟩ := all n lt
  have lo := prev.earlier slot lt
  have seen := lo.trans_le hi
  exact ⟨History.posted_meeting prev seen (σ.before wait ev (.inl lo)),
    History.posted_tail prev shape seen (σ.before wait ev (.inl lo))
      (fun _ h => all _ (h.trans lt))⟩

variable {σ}

theorem Progress.reached {r : Nat} (p : σ.Progress t m)
    (bound : r ≤ 2*level t m + 1)
    (extra : 2*level t m + 1 ≤ r → σ.H.SentTail t m) : σ.H.Reached t r := by
  intro n _
  rcases lt_trichotomy n m with lt|rfl|gt
  · exact ⟨fun _ => (p.earlier n lt).1,fun _ => (p.earlier n lt).2⟩
  · exact ⟨fun _ => p.current,extra⟩
  have := level_strict t gt
  constructor <;> intro <;> omega

theorem Progress.warp {sem w} (p : σ.Progress t m) (blocked : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full m],
      .read sem (.wait (.reached ((S.prog.env t).peers full))) w⟩)) : σ.Halt t := by
  refine ⟨2*level t m,p.reached (by omega) (by intro; omega),?_⟩
  intro all
  apply σ.meet_answer blocked ev
  intro u a c w
  have peer : Peers (S:=S) t u := ⟨congrArg Fin.val a,c,w⟩
  obtain ⟨width,order⟩ := level_peer (m:=m) peer
  exact (all u peer.1 m (by rw [width]; exact p.width)).1 (by rw [order])

theorem Progress.block (p : σ.Progress t m) (blocked : σ.X.Blocked σ.D σ.G b)
    (wait : σ.X.WaitsAt σ.D b) (gate : tailAt t m = .cta)
    (record : (σ.runs t)[i]? = some (Dispatch.barrier (S:=S) t m pc v))
    (ev : σ.X.ev b = .own t (t,i) 3 y)
    (phase : σ.H.barIndex t i = barriers (tailAt t) m) : σ.Halt t := by
  have current : σ.H.SentTail t m :=
    ⟨fun _ => ⟨i,pc,v,record,σ.before wait ev (.inr ⟨rfl,by decide⟩),phase⟩,
      fun d hd => by rw [gate] at hd; contradiction⟩
  refine ⟨2*level t m + 1,p.reached le_rfl (fun _ => current),?_⟩
  intro all
  apply σ.bar_answer blocked wait record ev
  intro u a _
  have grid := congrArg Fin.val a
  obtain ⟨n,width,hn,order,tag⟩ := level_bar grid gate
  obtain ⟨j,q,w,hr,post,index⟩ := ((all u grid n width).2 (by rw [order])).block hn
  exact ⟨j,n,q,w,hr,post,index.trans (tag.trans phase.symm)⟩

theorem Progress.round (p : σ.Progress t m) (blocked : σ.X.Blocked σ.D σ.G b)
    (gate : tailAt t m = .wait d)
    (record : (σ.runs t)[i]? = some (Cluster.wait (S:=S) t m pc d v))
    (ev : σ.X.ev b = .own t (t,i) 2 y) : σ.Halt t := by
  have ne := (level_arrive (u:=t) rfl gate).1
  have ht : t.1.val = 1 := by
    have := t.1.isLt
    have len : S.launches.length = 2 := by rw [σ.hl]; rfl
    omega
  have current : σ.H.SentTail t m :=
    ⟨fun h => by rw [gate] at h; contradiction,fun _ h => by rw [gate] at h; contradiction⟩
  refine ⟨2*level t m + 1,p.reached le_rfl (fun _ => current),?_⟩
  intro all
  apply σ.round_answer blocked ht record ev
  intro u hu
  have grid := hu.trans ht.symm
  obtain ⟨n,width,hn,order⟩ := (level_arrive grid gate).2
  obtain ⟨j,q,w,hr,post⟩ := ((all u grid n width).2 (by omega)).release d hn
  exact ⟨j,n,q,w,hr,post⟩

end Lachesis.Router.Stall
