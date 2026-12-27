import Kernels.AllReduce.Ring.Read
import Proofs.Kit.Loops

/-!
# The scalar tests

A returned scalar wait has passed the test against the marker. Conversely,
a wait cannot still be blocked if its payload is the last write to its
word in the completed part of the execution.
-/

namespace Lachesis.AllReduce.Word
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} {m : Nat}

theorem test (marker : m % 2^32 = 2^31) {x : Nat} (bound : x < 2^32) :
    (Cond.cmp .eq 32 false m true).eval (.num x) = some (decide (x ≠ 2^31)) := by
  rw [Cond.eval_cmp]
  change some (((((x % 2^32 : Nat) : Int) == ((m % 2^32 : Nat) : Int))) != true) = _
  rw [marker, Nat.mod_eq_of_lt bound]
  by_cases e : x = 2^31
  · subst x
    decide
  have ne : ((x : Int) == ((2^31 : Nat) : Int)) = false :=
    Bool.eq_false_iff.mpr fun eq => e (Int.ofNat_inj.mp (eq_of_beq eq))
  rw [ne, decide_eq_true e]
  rfl

theorem wait_full (h : G.Admitted) {r : E} {t q k raw sem v}
    (hr : G.ev r = .own t q k (.acc ⟨raw,.read sem (.wait (.cmp .eq 32 false m true)) v⟩))
    (marker : m % 2^32 = 2^31) : G.rv r ≠ .num (2^31) := by
  have yes := h.blocks_answers hr rfl
  change ((Cond.cmp .eq 32 false m true).eval v == some true) = true at yes
  rw [rv,acc?,hr]
  change v ≠ _
  intro eq
  rw [eq, test marker (by decide)] at yes
  contradiction

namespace Good

/-- Each byte of a returned number agrees with the same store. -/
private theorem returns {W : Word I.Loc E} (g : W.Good G)
    {i : Nat} {p : E} {src : E → I.Loc → Prop} {v : Val}
    (hp : W.Store i p) (ret : G.Returns src W.fp v)
    (all : ∀ l ∈ W.fp, src p l) (only : ∀ w l, src w l → w = p) :
    v = G.wv p := by
  obtain ⟨-, -, fp, n, small, val⟩ := g.store hp
  rcases ret with ⟨-,w,l,hw,rfl⟩ | ⟨⟨a,rfl,bound⟩,parts⟩
  · rw [only _ _ hw]
  rw [width_sum g.bytes] at bound
  rw [val]
  refine congrArg Val.num (num_eq_of_parts bound (by rw [g.length]; exact small) ?_)
  intro j hj
  have hit := List.getElem?_eq_getElem hj
  have width := g.bytes _ (List.getElem_mem hj)
  have eq := (parts p _ (all _ (List.getElem_mem hj))).2 j j (bits n (8*j) 8)
    hit (by rw [fp]; exact hit) (by rw [val, width, Val.part])
  rw [width, Val.part, Option.some.injEq] at eq
  exact eq

/-- The result of a wait outside the completed part is not available as a
read there. Its owner's later launches are absent too. Any later payload
would nevertheless need a word sent by one of those launches. -/
theorem latest {W : Word I.Loc E} (g : W.Good G) (h : G.Admitted)
    {i : Nat} {p : E} (hp : W.push i p)
    (clears : ∀ j c, i < j → ¬W.clear j c)
    (sample : ∀ j q, W.push j q → i+2 ≤ j →
      ∃ V : Word I.Loc E, ∃ r, V.Good G ∧ V.read (j-1) r ∧ G.rv r ≠ .num (2^31) ∧
        ∀ k s, i < k → ¬V.push k s) :
    ∀ j w, W.Store j w → j ≤ i := by
  intro j w hw
  by_contra! ij
  rcases hw with hq | hc
  · have := (g.fill _ _ (.inl hp)).trans (g.fill _ _ (.inl hq)).symm
    obtain ⟨V,r,v,hr,full,none⟩ := sample _ _ hq (by omega)
    obtain ⟨k,s,jk,hs,-⟩ := v.lower h hr full
    exact none k s (by omega) hs
  · exact clears _ _ ij hc

theorem not_blocked {D : E → Prop} {X : Exec I {e // D e}} {W : Word I.Loc {e // D e}}
    (g : W.Good X) (h : X.Admitted) (t : W.Drift X)
    {i : Nat} {p : {e // D e}} (hp : W.push i p) (latest : ∀ j w, W.Store j w → j ≤ i)
    {b : E} {th q k raw sem v}
    (hb : G.ev b = .own th q k (.acc ⟨raw,.read sem (.wait (.cmp .eq 32 false m true)) v⟩))
    (marker : m % 2^32 = 2^31) (fp : G.fp b = W.fp) : ¬G.Blocked D X b := by
  obtain ⟨wp,-,-,n,small,value,full⟩ := g.pushes _ _ hp
  have last := g.last h t (.inl hp) latest
  rintro ⟨-,z,ret,fail⟩
  rw [fp] at ret
  have eq : z = X.wv p := by
    refine g.returns (.inl hp) ret ?_ ?_
    · intro l hl
      refine ⟨by rwa [In,fp],wp,g.hit (.inl hp) hl,?_⟩
      intro u wu ul co
      rcases last l hl u wu ul with rfl | rev
      · exact h.wf.co_irrefl _ co
      · exact h.co_cycle co rev
    · rintro u l ⟨hl,wu,ul,final⟩
      rw [In,fp] at hl
      exact (last l hl u wu ul).resolve_right (final p wp (g.hit (.inl hp) hl))
  rw [eq,value,acc?,hb] at fail
  change some ((Cond.cmp .eq 32 false m true).eval (.num n) == some true) = some false at fail
  rw [test marker small, decide_eq_true full] at fail
  contradiction

end Good
end Lachesis.AllReduce.Word
