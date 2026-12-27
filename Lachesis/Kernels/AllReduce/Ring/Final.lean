import Proofs.Exist.Launches
import Kernels.AllReduce.Spec
import Kernels.AllReduce.Ring.Initial
import Kernels.AllReduce.Ring.Read

/-!
# The workspace after the final norm

All that is needed from a complete run, beyond the facts about prefixes,
is that each push has a clear in the next call, including a clear for the
dirty words at entry. The last call's pushes must be in its dirty prefixes.
We maximize the *call index*, with no assumption on the set of events.
-/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {E : Type}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {m b n y : Nat}

theorem globalBytes.ends_store (h : X.Admitted) {p : E}
    (wr : X.Writes p) (fp : X.fp p = globalBytes m b n) (v : X.wv p = .num y)
    (last : ∀ l ∈ globalBytes m b n, ∀ w, X.Writes w → X.In w l → w = p ∨ X.co w p) :
    Ends X m b n y := by
  intro i hi
  have hit : byte m (b+i) ∈ globalBytes m b n := mem.mpr ⟨i,hi,rfl⟩
  refine ⟨p, ⟨wr, by rwa [In,fp], ?_⟩, i, y, by rw [fp]; exact get hi, v, ?_⟩
  · intro w wl co
    rcases last _ hit w (h.wf.co_wf _ _ co).2.1 wl with rfl | rev
    · exact h.wf.co_irrefl _ co
    · exact h.co_cycle co rev
  · exact Option.some.inj (part_eight y i)

theorem globalBytes.ends_init {runs} (graph : S.prog.Executes runs X)
    (h : X.Admitted) (start : Starts S m b n y)
    (untouched : ∀ l ∈ globalBytes m b n, ∀ e, X.Writes e → X.In e l → X.IsInit e) :
    Ends X m b n y := by
  intro i hi
  have hit : byte m (b+i) ∈ globalBytes m b n := mem.mpr ⟨i,hi,rfl⟩
  obtain ⟨name,-,cover,same,-⟩ := graph
  obtain ⟨e,he⟩ := cover (.init (byte m (b+i))) (by simp [Prog.evAt])
  have eq := same e
  rw [he, Prog.evAt] at eq
  have init : X.ev e = .init (byte m (b+i)) (.num (y / 256^i % 256)) := by
    rw [← start_byte start hi]
    cases act : X.ev e <;> rw [act] at eq <;> simp [Event.mapE] at eq
    exact (congrArg₂ Event.init eq.1 eq.2).symm
  have wr : X.Writes e := by rw [Writes,init]; trivial
  have el : X.In e (byte m (b+i)) := by simp [In, fp, init]
  refine ⟨e, ⟨wr,el,?_⟩, 0, y / 256^i % 256, by rw [fp,init]; rfl, by rw [wv,init], ?_⟩
  · intro w wl co
    have ini := untouched _ hit _ (h.wf.co_wf _ _ co).2.1 wl
    have ne : w ≠ e := by rintro rfl; exact h.wf.co_irrefl _ co
    exact h.co_cycle co (h.wf.co_init _ _ ini wr ⟨_,wl,el⟩ ne)
  · simp [bits]

namespace Word

variable {W : Word (Option Nat × Loc) E}

theorem Good.ends (g : W.Good X) (h : X.Admitted) (t : W.Drift X)
    (fp : W.fp = globalBytes m b 4) {i : Nat} {p : E}
    (hp : W.Store i p) (latest : ∀ j w, W.Store j w → j ≤ i) (v : X.wv p = .num y) :
    Ends X m b 4 y := by
  obtain ⟨wr,-,f,-⟩ := g.store hp
  apply globalBytes.ends_store h wr (f.trans fp) v
  rw [← fp]
  exact g.last h t hp latest

private theorem finish {runs} (graph : S.prog.Executes runs X) (h : X.Admitted)
    (fp : W.fp = globalBytes m b 4) (g : W.Good X) (t : W.Drift X)
    (size : ∀ i e, W.Store i e → i < C.rows.length)
    (start : Starts S m b 4 (2^31) ∨ ∃ c, W.clear 0 c)
    (next : ∀ i e, W.push i e → (i+1 < C.rows.length → ∃ c, W.clear (i+1) c) ∧
      (i+1 = C.rows.length → Due C.after b)) :
    ∃ v, Ends X m b 4 v ∧ (¬Due C.after b → v = 2^31) := by
  classical
  by_cases written : ∃ i e, W.Store i e
  · obtain ⟨j,q,hq⟩ := written
    let P := fun i => ∃ e, W.Store i e
    let i := Nat.findGreatest P C.rows.length
    obtain ⟨p,hp⟩ : P i := Nat.findGreatest_spec (P := P) (size _ _ hq).le ⟨q,hq⟩
    have latest (k w) (hw : W.Store k w) : k ≤ i :=
      Nat.le_findGreatest (size _ _ hw).le ⟨w, hw⟩
    obtain ⟨-,-,-,v,-,val⟩ := g.store hp
    refine ⟨v,g.ends h t fp hp latest val,?_⟩
    intro clean
    rcases hp with push | clear
    · rcases (show i+1 ≤ C.rows.length from size _ _ (.inl push)).eq_or_lt with eq | lt
      · exact (clean ((next _ _ push).2 eq)).elim
      obtain ⟨c,hc⟩ := (next _ _ push).1 lt
      exact (Nat.not_succ_le_self i (latest _ _ (.inr hc))).elim
    · exact Val.num.inj (val.symm.trans (g.clears _ _ clear).2.2.2)
  rcases start with marker | ⟨c,hc⟩
  · refine ⟨_,globalBytes.ends_init graph h marker ?_,fun _ => rfl⟩
    intro l hl w ww wl
    rw [← fp] at hl
    by_contra ni
    obtain ⟨j,hj⟩ := g.writes _ _ hl ww wl ni
    exact written ⟨j,w,hj⟩
  · exact (written ⟨0,c,.inr hc⟩).elim

/-- The `Output.empty` clause, from the histories of the aligned words. -/
theorem empty {ds runs} (hc : Contract C S ds) (graph : S.prog.Executes runs X) (h : X.Admitted)
    (done : ∀ r < 8, ∀ b < 3*C.size, b%4 = 0 → ∃ W : Word (Option Nat × Loc) E,
      W.fp = globalBytes r b 4 ∧ W.Good X ∧ W.Drift X ∧
      (∀ i e, W.Store i e → i < C.rows.length) ∧ (Due C b → ∃ c, W.clear 0 c) ∧
      (∀ i e, W.push i e → (i+1 < C.rows.length → ∃ c, W.clear (i+1) c) ∧
        (i+1 = C.rows.length → Due C.after b))) :
    ∀ r < 8, ∀ b < 3 * C.size, (∃ e y, Last X e (byte r b) ∧ At X e (byte r b) y) ∧
      (b % 4 = 0 → ¬Due C.after b → Ends X r b 4 (2^31)) := by
  intro r hr b hb
  have word (a) (ha : a < 3*C.size) (aligned : a%4 = 0) :
      ∃ v, Ends X r a 4 v ∧ (¬Due C.after a → v = 2^31) := by
    obtain ⟨W,fp,g,t,size,initial,next⟩ := done r hr a ha aligned
    refine finish graph h fp g t size ?_ next
    exact (Classical.em (Due C a)).symm.imp ((hc.empty _ hr _ ha).2 aligned) initial
  constructor
  · obtain ⟨v,final,-⟩ := word (b-b%4) (by omega) (by omega)
    obtain ⟨e,last,value⟩ := final (b%4) (by omega)
    rw [show b - b%4 + b%4 = b by omega] at last value
    exact ⟨e,_,last,value⟩
  · intro aligned clean
    obtain ⟨v,final,marker⟩ := word b hb aligned
    rwa [marker clean] at final

end Word
end Lachesis.AllReduce
