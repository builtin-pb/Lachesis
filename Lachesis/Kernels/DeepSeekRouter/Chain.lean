import Kernels.DeepSeekRouter.Matching
import Kernels.DeepSeekRouter.Slots

/-! # Stepping through the meetings of one warp

The induction has two inputs. A visible obstruction in the current
phase must be a meeting. At such a meeting, the operands delivered by
the thirty-two lanes suffice for discharging the reply conditions.
Earlier phases can be used in both proofs. -/

namespace Lachesis.Router.Meet
open Front Exec Warp

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {allow : S.Thread → Record → Prop}
    {P : ∀ u, H.Prefix u (allow u)} {m n : Nat} {site : Nat → Nat}

def Sufficient (P : ∀ u, H.Prefix u (allow u)) (t : S.Thread) (m : Nat) : Prop :=
  ∀ r, (H.runs t)[(P t).cut]? = some r → ∀ o ins,
    First r ((S.prog.env t).meet full m) o ins → Sent (P t) m (P t).cut o →
    Sources P t m ins → r.fails = false → allow t r

theorem chain (F : Frame H)
    (plans : ∀ u, Peers (S := S) t u → ∀ m < n, Plan (P u) site m)
    (noRead : ∀ m < n, (∀ u, Peers (S := S) t u → Through (P u) m) →
      ∀ u, Peers (S := S) t u → Begins (P u) m)
    (enough : ∀ m < n, (∀ u, Peers (S := S) t u → Through (P u) m) →
      ∀ u, Peers (S := S) t u → Sufficient P u m) :
    ∀ u, Peers (S := S) t u → Through (P u) n := by
  have more : ∀ k ≤ n, ∀ u, Peers (S := S) t u → Through (P u) k := by
    intro k
    induction k with
    | zero => exact fun _ _ _ h => (Nat.not_lt_zero _ h).elim
    | succ k ih =>
      intro bound u hu hm
      have old := ih (Nat.le_of_succ_le bound)
      rcases (Nat.le_of_lt_succ hm).lt_or_eq with lt|eq
      · exact old u hu lt
      have ready : Ready P u site k :=
        ⟨fun _ h => plans _ (hu.trans h) k bound,
         fun _ h => old _ (hu.trans h),
         fun _ h => noRead k bound old _ (hu.trans h)⟩
      exact ready.clear F eq (enough k bound old u hu)
  exact more n le_rfl

theorem bounded {allow : Record → Prop} {P : H.Prefix t allow} {l o ins} {r : Actions}
    (w : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] r)
    (h : MeetR (P.recd P.cut) l o ins)
    (live : ¬Exited (S.prog.env t) (P.state P.cut)) : (P.state P.cut).meets < m := by
  have lt := (P.upper w).lt_of_ne (by
    intro eq
    rw [eq] at live
    exact live (by rw [Exited,w.here.pc,List.getElem?_eq_none (by omega)]))
  rw [← w.here.mt]
  exact strict (P := P) h (fun x _ hx => (w.path.at_step (Nat.zero_le _) hx).1) lt

theorem met_first {allow : Record → Prop} {P : H.Prefix t allow} {r l x ins}
    (hr : (H.runs t)[P.cut]? = some r) (first : First r l x ins) :
    ∃ y ys, MeetR (P.recd P.cut) l y ys := by
  rcases P.boundary _ hr with eq|⟨z,v⟩
  · rw [eq]; exact ⟨x,ins,0,0,first⟩
  obtain ⟨g,i,line,st⟩ := stepFacts v
  obtain ⟨mask,on_,el,_⟩ := st.meet l x ins ⟨0,0,first⟩
  obtain ⟨g',i',line',st'⟩ := stepFacts (P.toTrack.valid (i := P.cut) ⟨_,_,v⟩)
  obtain ⟨eg,ei⟩ := Prod.mk.inj (Option.some.inj (line'.symm.trans line))
  subst g' i'
  rw [el]
  exact st'.fires on_ mask

theorem clear {allow : Record → Prop} {P : H.Prefix t allow} {rs : Actions}
    (w : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (h : Through P m) (last : ∀ a, m ≤ a → Begins P a) : P.Clear := by
  intro r hr seen
  by_cases pre : (P.state P.cut).meets < m
  · exact h pre _ hr seen
  obtain ⟨_,_,_,first⟩ := last _ (Nat.le_of_not_lt pre) rfl _ hr seen
  obtain ⟨_,_,hit⟩ := met_first (P := P) hr first
  exact (pre (bounded w hit (at_cut hr).1)).elim

end Lachesis.Router.Meet
#print axioms Lachesis.Router.Meet.chain
