import Kernels.MoeDispatch.Combine.Frame
import Proofs.Kit.Flow.Arith

/-! # Following an output address through branches

A trace tracks only the registers that the next address calculation
will use. Its invariant records that any global writes so far target
the private allocation. It has no premise about read values. -/

namespace Lachesis.Dispatch.Combine.Static
open Front Flow

variable {S : Launches} {t : S.Thread} {good : Record → Prop}
  {T : Track (S.prog.env t) good}

structure Trace (T : Track (S.prog.env t) good) (i j pc : Nat) (b : Regs) (early := false) : Prop where
  le : i ≤ j
  localOnly : ∀ k, i ≤ k → k < j → Local t.1.val (T.recd k) early
  pos : (T.state j).pc = pc
  kn : Knows (T.state j) b

noncomputable def check (a stop : Nat) (keys : List Reg) (early := false) : Bool :=
  stop ≤ Site.combineEnd && (List.range' a (stop-a)).all fun k =>
    forward early k stop keys (combineText.line k).2

namespace Trace
variable {early : Bool} {i j k pc pc' m stop : Nat} {b b' : Regs} {rs : List (Nat × Record)}

theorem atState (h : (T.state i).pc = pc) (hb : Knows (T.state i) b) :
    Trace (t:=t) T i i pc b early := ⟨le_rfl,by intros; omega,h,hb⟩

variable (p : Trace (t:=t) T i j pc b early)
include p

theorem keep (b' : Regs) (hk : Keeps b b') : Trace (t:=t) T i j pc b' early :=
  ⟨p.le,p.localOnly,p.pos,fun _ _ hv => p.kn (hk.lookup hv)⟩

theorem walk : T.Walk j j pc (T.state j).meets b [] :=
  .beginAt ⟨p.pos,rfl,p.kn,trivial⟩

theorem join (q : T.Walk j k pc' m b' rs) (hr : ∀ a r, (a,r) ∈ rs → Local t.1.val r early) :
    Trace (t:=t) T i k pc' b' early := by
  refine ⟨p.le.trans q.path.le,?_,q.here.pc,q.here.kn⟩
  intro a lo hi
  rcases Nat.lt_or_ge a j with h|h
  · exact p.localOnly a lo h
  rcases (q.path.at_step h hi).2 with eq|mem
  · rw [eq]; exact quiet
  · exact hr a _ mem

theorem silent (q : T.Walk j k pc' m b' []) : Trace (t:=t) T i k pc' b' early :=
  p.join q (by simp)

theorem region (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (upto : pc ≤ stop) (test : check pc stop (b.map Prod.fst) early) :
    ∃ k, j ≤ k ∧ Trace (t:=t) T i k stop b early := by
  have limit : stop ≤ Site.combineEnd :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp test).1
  have advance (d : Nat) (lo : pc ≤ d) (hi : d < stop) :=
    List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp test).2 d
      (List.mem_range'.mpr ⟨d-pc,by omega,by omega⟩)
  suffices goal : ∀ q a, pc ≤ a → a ≤ stop → Trace (t:=t) T i q a b early →
      ∃ k, q ≤ k ∧ Trace (t:=t) T i k stop b early from goal _ _ le_rfl upto p
  intro q a low high cur
  induction depth : stop-a using Nat.strong_induction_on generalizing q a with
  | ind n ih =>
    rcases high.lt_or_eq with lt | eq
    · have hp := cur.pos
      have line := h.code (Nat.blt_eq.mpr (lt.trans_le limit))
      have real : (S.prog.env t).code[(T.state q).pc]? = some (combineText.line a) := by
        rw [hp]; exact line
      have tr := T.live (i:=q) real
      obtain ⟨hr,h₁,h₂,h₃⟩ :=
        frame (show (T.state q).pc < stop by omega)
          (keys:=b.map Prod.fst) (by rw [hp]; exact advance a low lt) real tr
      have next : Trace (t:=t) T i (q+1) (T.state (q+1)).pc b early := by
        refine ⟨cur.le.trans (Nat.le_succ _),?_,rfl,?_⟩
        · intro l l₁ l₂
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l₂) with lt | rfl
          · exact cur.localOnly _ l₁ lt
          · exact hr
        · intro x y hy
          have hm : (x,y) ∈ b := by
            obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hy
            rw [eq]; simp
          rw [h₃ x (List.mem_map.mpr ⟨_,hm,rfl⟩)]
          exact cur.kn hy
      obtain ⟨k,l,hk⟩ := ih (stop-(T.state (q+1)).pc) (by omega) _ _ (by omega) h₂ next rfl
      exact ⟨k,by omega,hk⟩
    · subst a
      exact ⟨q,le_rfl,cur⟩

end Trace
end Lachesis.Dispatch.Combine.Static
