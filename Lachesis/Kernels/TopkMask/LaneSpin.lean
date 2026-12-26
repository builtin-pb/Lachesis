import Kernels.TopkMask.LaneLast

/-! # The leader cannot still wait once the three marks are present

This poll returns a number, so the last value must be established
byte by byte. All bytes are supplied by the same 32-bit increment.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical

private theorem last_num {I : Ids} {E : Type} {G : Exec I E} {w : E}
    {word : List I.Loc} {n : Nat} {v : Val} {src : E → I.Loc → Prop}
    (fp : G.fp w = word) (val : G.wv w = .num n)
    (bits8 : ∀ l ∈ word, (G.space l).bits = 8) (size : n < 2^(8*word.length))
    (all : ∀ l ∈ word, src w l) (only : ∀ z l, src z l → z = w)
    (ret : G.Returns src word v) : v = .num n := by
  rcases ret with ⟨obj,z,l,hz,rfl⟩ | ⟨⟨a,rfl,bound⟩,parts⟩
  · obtain rfl := only z l hz
    rw [val] at obj
    cases obj
  rw [width_sum bits8] at bound
  refine congrArg Val.num (num_eq_of_parts bound size ?_)
  intro i hi
  have hit : word[i]? = some word[i] := List.getElem?_eq_getElem hi
  have bits' := bits8 _ (List.getElem_mem hi)
  have eq := (parts w word[i] (all _ (List.getElem_mem hi))).2 i i (bits n (8*i) 8)
    hit (by rw [fp]; exact hit) (by rw [val,bits',Val.part])
  rw [bits',Val.part,Option.some.injEq] at eq
  exact eq

variable {S : Launches} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    {runs : S.Thread → List Record} {κ : Fin S.launches.length}
    {raw word : List (Option Nat × Loc)} {A : Finset {e // D e}} {phase cta : {e // D e} → Nat}
    {N m : Nat} {b : E} {t : S.Thread}

theorem spin (hc : Contract S [text.program]) (ha : S.Admits [text.program])
    (hi : S.prog.Runs runs) (hx : S.prog.Executes runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ok : G.Admitted)
    (P : (History.done hc ha hi hx hang hp ok).Group κ raw word A phase cta N)
    (later : ∀ t : S.Thread, κ.val < t.1.val → ∀ e, X.thOf e = some t → ¬D e)
    {q k v} (hb : X.ev b = .own t q k (.acc ⟨raw,.read (.strong .acquire .gpu)
      (.wait (.cmp .lt 32 true (3*(m+1)) true)) v⟩)) (fp : X.fp b = word)
    (enough : 3*(m+1) ≤ A.card) (notfull : A.card < 3*N) : ¬X.Blocked D G b := by
  have latest (u : S.Thread) (lt : κ.val < u.1.val) (e : {e // D e}) : G.thOf e ≠ some u := by
    intro hu
    have eq : G.thOf e = X.thOf e.val := by
      unfold thOf
      rw [←hp.1 e]
      cases G.ev e with
      | init | own => rfl
      | unit i a => simp only [Event.mapE,←hp.1]; cases G.ev i <;> rfl
    exact later u lt e.val (eq.symm.trans hu) e.property
  have pos : 0 < A.card := by omega
  obtain ⟨w,hw,val,last⟩ := P.last latest pos notfull
  have len := P.length
  have small := P.small
  have bound : A.card < 2^(8*word.length) := by rw [len]; omega
  rintro ⟨_,z,ret,fail⟩
  rw [fp] at ret
  have eq : z = .num A.card := by
    refine last_num (G := G) (P.mark w hw).1 val P.bytes bound ?_ ?_ ret
    · intro l hl
      have st := P.store hw hl
      refine ⟨by rwa [In,fp],st.1,st.2.1,?_⟩
      intro u wr hit co
      rcases last l hl u wr hit with rfl|rev
      · exact ok.wf.co_irrefl _ co
      · exact ok.co_cycle co rev
    · rintro u l ⟨hl,wr,hit,final⟩
      rw [In,fp] at hl
      exact (last l hl u wr hit).resolve_right (final w (P.rmw hw).2.1 (P.store hw hl).2.1)
  rw [eq,acc?,hb] at fail
  change some ((Cond.cmp .lt 32 true (3*(m+1)) true).eval (.num A.card) == some true) =
    some false at fail
  rw [reached (by omega) (by omega),decide_eq_true enough] at fail
  contradiction

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.spin
