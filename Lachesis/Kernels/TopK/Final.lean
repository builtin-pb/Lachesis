import Kernels.TopK.Exist
import Kernels.TopK.PathA
import Proofs.Kit.Value.Observe

/-! # From a row's last memory to the end of the run -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- Write `w` is the last at `l` and left `b` there. -/
def Stands (G : Exec (ids (Thread k) Nat Nat Loc) E) (l : Loc) (b : Nat) : Prop := ∃ w, G.Writes w ∧ G.In w l ∧ (G.fp w).Nodup ∧ Byte G w l b ∧ ∀ w', G.Writes w' → G.In w' l → w' = w ∨ G.co w' w

/-- **A word whose bytes stand** ends as their number, and as no other. -/
theorem ends_word (ha : G.Admitted) {ls : Fp} (h8 : ∀ l ∈ ls, (G.space l).bits = 8) {v : Nat} (hv : v < 256 ^ ls.length) (hs : ∀ i l, ls[i]? = some l → Stands G l (v / 256 ^ i % 256)) : ∀ x, Ends G ls x ↔ x = v := by
  have src {i : Nat} {l : Loc} (hi : ls[i]? = some l) : ∃ w, (∀ e, (l ∈ ls ∧ G.Writes e ∧ G.In e l ∧ ∀ e', G.Writes e' → G.In e' l → ¬G.co e e') ↔ e = w) ∧ (G.fp w).Nodup ∧ Byte G w l (v / 256 ^ i % 256) := by
    obtain ⟨w, h1, h2, h3, h4, h5⟩ := hs i l hi
    refine ⟨w, fun e => ⟨fun ⟨_, g1, g2, g3⟩ => (h5 e g1 g2).resolve_right (g3 w h1 h2), ?_⟩, h3, h4⟩
    rintro rfl
    refine ⟨List.mem_of_getElem? hi, h1, h2, fun e' g1 g2 hco => ?_⟩
    rcases h5 e' g1 g2 with rfl | h
    · exact ha.wf.co_irrefl _ hco
    · exact ha.co_cycle hco h
  have e8 : 2 ^ (8 * ls.length) = 256 ^ ls.length := by rw [pow_mul]; rfl
  intro x
  constructor
  · rintro (⟨ho, _⟩ | ⟨⟨_, hm, hxb⟩, slices⟩)
    · cases ho
    obtain rfl := Val.num.inj hm
    rw [width_sum h8, e8] at hxb
    rw [← Nat.mod_eq_of_lt hxb, ← Nat.mod_eq_of_lt hv]
    refine mod_of_bytes _ _ _ fun i hi => ?_
    have hl := List.getElem?_eq_getElem hi
    obtain ⟨w, hw, hnd, p, m, hp, hwv, hb⟩ := src hl
    have := (slices w _ ((hw w).2 rfl)).2 i p (m / 256 ^ p % 256) hl hp (by rw [h8 _ (List.getElem_mem hi), hwv, part_eight])
    rw [h8 _ (List.getElem_mem hi), part_eight] at this
    rw [hb]; exact Option.some.inj this
  · rintro rfl
    refine .inr ⟨⟨x, rfl, by rw [width_sum h8, e8]; exact hv⟩, fun e l h => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h.1
    obtain ⟨w, hw, hnd, p, m, hp, hwv, hb⟩ := src hi
    obtain rfl := (hw e).1 h
    refine ⟨by rw [hwv]; rfl, fun i' j y hi' hj hy => ?_⟩
    obtain ⟨w', hw', -, p', m', hp', hwv', hb'⟩ := src hi'
    obtain rfl := (hw' e).1 h
    rw [hwv] at hwv'; cases hwv'
    have hjp : j = p' := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj; obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hp'
      exact (List.Nodup.getElem_inj_iff hnd).1 (h2.trans h4.symm)
    subst hjp
    rw [h8 _ h.1] at hy ⊢
    rw [hwv, part_eight] at hy
    rw [part_eight, hb']; exact hy

section
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {End : Nat → Mem → Prop} {N N' B : Nat} {S : Setup k d}

/-- A write of a byte of the host's memory names no byte twice. -/
theorem write_nodup (W : World k d T0 runs G n) (fit : Exist.Fit (k.prog d)) (hr : ∀ t, ∃ z, Run (env k d t) (env k d t).start (runs t) z) {w : E} {l : Loc} (hw : G.Writes w) (hl : G.In w l) (hB : ∃ a b, l = .heap a b) : (G.fp w).Nodup := by
  have hB' : IsB l := by obtain ⟨_, _, rfl⟩ := hB; trivial
  by_cases hi : G.IsInit w
  · obtain ⟨l', v, he⟩ := hi
    simp [Exec.fp, he]
  obtain ⟨t, i, hwa⟩ := W.write_at hw hl hB' hi
  cases hwa with
  | @own r fp o he ho hi hr' hl hR =>
    obtain ⟨z, hz⟩ := hr t
    obtain ⟨_, _, hv⟩ := Lachesis.Realizable.run_valid hz (List.mem_of_getElem? hr')
    have hx : (.acc ⟨fp, o⟩ : Ev Loc) ∈ r.own.flatten := by
      obtain ⟨i', j, r', h0, -, hr2, hx, -⟩ := W.own he
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      obtain rfl := Option.some.inj (hr'.symm.trans hr2)
      obtain ⟨ro, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      exact List.mem_flatten.2 ⟨ro, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
    rw [show G.fp w = fp by simp [Exec.fp, he, Ev.fp]]; exact (fit.nodup t _ _ _ hv).1 _ hx ho
  | copy hi hr' hd htx hj hc =>
    exfalso
    obtain ⟨a, b, rfl⟩ := hB
    have own {al q p : Nat} {fp : Fp} (he : (env k d t).bytes (.sp .shared) al q p = some fp) (hl : Loc.heap a b ∈ fp) : False := by
      obtain ⟨_, _, e⟩ := bytes_shared W.set he _ hl; cases e
    obtain ⟨_, _, _, _, _, _, _, _, _, -, hr3, -, h2, h3⟩ := hd.unit (by simp [tileRec])
    obtain ⟨-, rfl, rfl, -⟩ := tile_inj hr3
    rcases hc with ⟨-, h⟩ | ⟨-, h⟩
    · exact own h2 h
    · exact own h3 h

theorem Plan.finals (P : Plan S T0 M0 Inp Gx D End N N' B) (W : World k d T0 runs G n) (hst : Stall runs n) (fit : Exist.Fit (k.prog d)) (hr : ∀ t, ∃ z, Run (env k d t) (env k d t).start (runs t) z) {ρ : Nat} (hρ : ρ < rows k) :
    ∃ M, End ρ M ∧ ∀ l b, (∃ i o, l = .heap i o) → Gx ρ l → M l = .num b → Stands G l b := by
  obtain ⟨-, σ, M, h1, h2, h3⟩ := (P.steps W hρ).2 hst
  refine ⟨M, h1, fun l b hh hg hb => ?_⟩
  have hc := h3 l
  rw [hb] at hc
  obtain ⟨-, hB, w, g1, g2, g3, g4, g5⟩ := hc
  refine ⟨w, g2, g3, write_nodup W fit hr g2 g3 hh, g4, fun w' e1 e2 => g5 w' ?_ e1 e2⟩
  by_cases hi : G.IsInit w'
  · exact .inl hi
  obtain ⟨t, i, hwa⟩ := W.write_at e1 e2 hB hi
  have hrow : rw_ k t.1 = ρ := by
    by_contra hne
    exact P.gx _ _ l hne ((P.write W hwa).2.2.2 (.inl hh)) hg
  exact .inr ⟨t, i, hwa.of.1, hrow, Nat.lt_succ_of_le ((h2 t hrow).1 i hwa.of.2.le)⟩
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Plan.finals
