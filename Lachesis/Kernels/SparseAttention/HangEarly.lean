import Kernels.SparseAttention.HangPartners

/-! # No warp is blocked on its initial rendezvous -/

namespace Lachesis.SparseAttention.Progress
open Front Stall

variable {k : KLaunch} {d : KDecoded} {S : Stall k d} {t u : Thread k}
  {x : Point} {b : S.E} {i j m n p q : Nat} {r : Rec} {a : Access Loc Empty .thread}

theorem blocks_at (w : Waiting S t i p a b) (hr : (S.H.runs t)[i]? = some r) :
    ∃ j, Blocks r p j a := by
  obtain ⟨j,hj⟩ := w.own
  change (S.runs t)[i]? = some r at hr
  rw [own_at hr] at hj
  exact ⟨j,hj,w.blocks⟩

private theorem met_positive {pc arg : Nat} {v : Told} {tail : List (List (Ev Loc))}
    (h : Blocks ⟨Tree.met t m pc arg false v ++ tail,[]⟩ p j a) : 0 < p := by
  obtain ⟨hit,block⟩ := h
  cases p with
  | zero =>
    rcases j with _|_|j <;> simp [Tree.met] at hit
    subst a; cases block
  | succ => omega

theorem arriveBefore (meet : x.kind.meets = true) (emit : Emission t m r (some x.kind)) :
    ∃ q ≤ 1, ∃ s v,
      (r.own[q]?).bind (·[1]?) = some (.acc
        ⟨[.meet t.1 (wp t) full m],.rmw s .rendezvousArrive none v⟩) ∧
      ∀ p j a, Blocks r p j a → q < p := by
  rcases x with ⟨n,c⟩
  cases c with
  | tick => cases meet
  | warp =>
    obtain ⟨q,le,s,v,eq,f⟩ := Ordinary.arrives emit
    exact ⟨q,le,s,v,eq,fun p j a h => (f p j a h).1⟩

  | reserve =>
    obtain ⟨v,w,rfl⟩ := emit
    exact ⟨0,by decide,_,_,rfl,fun _ _ _ h => met_positive h⟩
  | named bar =>
    obtain ⟨pc,v,rfl⟩ := emit
    exact ⟨0,by decide,_,_,rfl,fun _ _ _ h => met_positive h⟩

theorem Least.early (z : Least S t x) (meet : x.kind.meets = true) (hc : u.1 = t.1)
    (hw : wp u = wp t) :
    Warp.Early S.G S.D u (.meet t.1 (wp t) full (index S.H t x.rank)) := by
  obtain ⟨mem,hm⟩ := warpPartner z.mem meet hc hw
  rw [← hc,← hw,← hm]
  rcases z.status hc mem le_rfl with ⟨i,here,w⟩|⟨_,i,p,a,b,waiter,w⟩
  · obtain ⟨r,hr,emit⟩ := w.effect
    obtain ⟨q,hq,s,v,eq,_⟩ := arriveBefore meet emit
    obtain ⟨e,he⟩ := here i le_rfl (p := q) (q := 1)
      (z := .acc ⟨[.meet u.1 (wp u) full (index S.H u x.rank)],.rmw s .rendezvousArrive none v⟩)
      (by rw [own_at hr]; exact eq)
    exact ⟨e.val,_,_,_,_,e.property,hq,S.sub.own_iff.mp he⟩

  · obtain ⟨r,hr,emit⟩ := w.effect
    obtain ⟨q,hq,s,v,eq,earlier⟩ := arriveBefore meet emit
    obtain ⟨j,hj⟩ := blocks_at waiter hr
    change (S.runs u)[i]? = some r at hr
    obtain ⟨e,he⟩ := waiter.before (.inr ⟨rfl,earlier p j a hj⟩) (n := 1)
      (z := .acc ⟨[.meet u.1 (wp u) full (index S.H u x.rank)],.rmw s .rendezvousArrive none v⟩)
      (by rw [own_at hr]; exact eq)
    exact ⟨e.val,_,_,_,_,e.property,hq,S.sub.own_iff.mp he⟩

theorem Least.no_reached (z : Least S t x) (meet : x.kind.meets = true)
    (w : Waiting S t i p a b) {s v}
    (eq : a = ⟨[.meet t.1 (wp t) full (index S.H t x.rank)],.read s (.wait (.reached n)) v⟩)
    (h : n = 32 ∨ n = 33 ∧ Warp.Extra S.G S.D (.meet t.1 (wp t) full (index S.H t x.rank))) :
    False := by
  subst a
  have single : d.paired = false := by rw [S.setup.program]; rfl
  refine Exec.AnswersLast.not_blocked ?_ (S.blocked _ w.waits)
  exact Warp.answer (.unpaired single) S.issued S.ex S.hang S.sub S.ok w.event
    (fun _ hc hw _ => z.early meet hc hw) (by rw [S.setup.peers t]; exact h)

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Least.early
