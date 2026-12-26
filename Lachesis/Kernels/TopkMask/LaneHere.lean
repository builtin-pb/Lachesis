import Kernels.TopkMask.LaneStage
import Kernels.TopkMask.LaneBlocked
import Kernels.TopkMask.LaneEarlier

/-! # Arrivals known at the pending meeting

The first part of a collective contains both the offer and the
rendezvous arrival. If the CTA wait is pending the CTA arrival has
also been admitted. These facts involve no completed reads at the
pending stage.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical
variable {S : Launches} {E : Type} {D : E → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    {H : History S} {t : S.Thread} {i j k m pc : Nat} {b : E}
    {x : Ev (Option Nat × Loc)} {sites : S.Thread → Nat → Nat}

def WarpAt (H : History S) (t : S.Thread) (m : Nat) : Prop :=
  ∃ a j v, H.X.ev a = .own t (t,j) 0 (.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none v⟩)

def CtaAt (H : History S) (t : S.Thread) (p : Nat) : Prop :=
  ∃ a j y, H.X.ev a = .own t (t,j) 2 y ∧ H.barAt t j ∧ H.barIndex t j = p

theorem at_wait {runs} (hx : S.prog.Executes runs X) (hp : X.RestrictsTo D G)
    (wait : X.WaitsAt D b) (hb : X.ev b = .own t (t,i) k x)
    {n a y} (lt : n < k) (hy : ownAt runs t i n a = some y) :
    ∃ e, G.ev e = .own t (t,i) n y := by
  obtain ⟨_,_,_,_,ro,_⟩ := hx.upTo
  obtain ⟨e,he⟩ := hx.own_event hy
  exact ⟨⟨e,wait.2.2 e (Prog.po_own ro he hb (.inr ⟨rfl,lt⟩))⟩,hp.own he⟩

private theorem bar_site {r : Record} {y : Told} (h : Meeting t m pc r)
    (hr : r = Bar.arrival (S.prog.env t) pc m y) : IsBar pc := by
  cases h with
  | bar line => exact line
  | shuffle _ rep =>
    have len := congrArg (fun r : Record => r.own.length) hr
    cases rep <;> simp [Bar.arrival,barEvs,record,StepOut.fail,syncEvs] at len

theorem Aligned.here (h : Aligned H sites)
    (hb : X.ev b = .own t (t,i) k x) (ho : ownAt H.runs t i k j = some x)
    (block : X.blocks b) (post : Posted H.runs t i)
    (before : ∀ {n a y}, n < k → ownAt H.runs t i n a = some y →
      ∃ e, H.X.ev e = .own t (t,i) n y) :
    let q := count (H.runs t) i
    WarpAt H t q ∧
    ((k = 1 ∧ ∃ v, x = .acc ⟨[(S.prog.env t).meet full q],
      .read .weak (.wait (.reached 32)) v⟩) ∨
    (k = 3 ∧ IsBar (sites t q) ∧ CtaAt H t (barriersBefore (sites t) q) ∧
      H.barIndex t i = barriersBefore (sites t) q ∧
      ∃ v, (H.runs t)[i]? = some (Bar.arrival (S.prog.env t) (sites t q) q v))) := by
  obtain ⟨l,o,y,hy⟩ := post
  have lt := (H.stage_zero hb ho block).1
  obtain ⟨_,he⟩ := before lt hy
  obtain ⟨m,r,hr,hm⟩ := h.locate he (.inr ⟨_,_,_,rfl⟩)
  rw [ownAt,hr,Option.bind_some] at ho
  obtain ⟨⟨v,hv⟩,rest⟩ := hm.wait_cases H hb ho block
  dsimp only
  rw [index_of_meet hr hm.rendezvous]
  constructor
  · obtain ⟨a,ha⟩ := before (a := 1) lt (by rw [ownAt,hr]; exact hv)
    exact ⟨a,i,v,ha⟩
  rcases rest with w|⟨rfl,u,hu⟩
  · exact .inl w
  have line := bar_site hm hu
  subst r
  have idx := h.index he hr
  refine .inr ⟨rfl,line,?_,idx,_,hr⟩
  have arr : ownAt H.runs t i 2 0 = some (.acc ⟨[(S.prog.env t).bar 0],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 1024 1) none (u.own 2)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨a,ha⟩ := before (by decide) arr
  exact ⟨a,i,_,ha,⟨_,_,_,hr⟩,idx⟩

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.Aligned.here
