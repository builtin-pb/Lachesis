import Proofs.Kit.Real
import Proofs.Kit.Launch

/-!
# Read values across growing runs

Pack words of a common width. Preserve the sources of an earlier read when
new writes follow it. A retrying CAS preserves the bits a poll tests.
-/

namespace Lachesis.Realizable

/-- `Proofs/Kit/Step.lean`'s bits_pack at a variable width, bytes and cells alike. -/
theorem slice (k : Nat) : ∀ (ws : List Nat), (∀ w ∈ ws, w < 2 ^ k) → ∀ (i w : Nat), ws[i]? = some w →
    bits (ws.foldr (fun w n => w + 2 ^ k * n) 0) (k * i) k = w
  | [], _, _, _, h => by simp at h
  | y :: ys, hb, 0, w, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [bits, List.foldr_cons, Nat.mul_zero, pow_zero, Nat.div_one]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb _ (by simp))]
  | y :: ys, hb, i + 1, w, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := slice k ys (fun z hz => hb z (by simp [hz])) i w h
    simp only [bits, List.foldr_cons] at ih ⊢
    generalize List.foldr (fun w n => w + 2 ^ k * n) 0 ys = N at ih ⊢
    have hd : (y + 2 ^ k * N) / 2 ^ k = N := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt (hb y (by simp)), Nat.zero_add]
    rw [Nat.mul_succ, Nat.add_comm _ k, pow_add, ← Nat.div_div_eq_div_mul, hd, ih]

/-- A packed base-`2^k` number of digits each below `2^k` fits the total width (`Exec.Returns`'s number bound). -/
theorem pack_lt (k : Nat) : ∀ (ws : List Nat), (∀ w ∈ ws, w < 2 ^ k) →
    ws.foldr (fun w n => w + 2 ^ k * n) 0 < 2 ^ (k * ws.length)
  | [], _ => by simp
  | y :: ys, hb => by
    have hy := hb y (by simp)
    have ih := pack_lt k ys (fun z hz => hb z (by simp [hz]))
    have key : y + 2 ^ k * ys.foldr (fun w n => w + 2 ^ k * n) 0 < 2 ^ k * 2 ^ (k * ys.length) :=
      calc y + 2 ^ k * ys.foldr (fun w n => w + 2 ^ k * n) 0
          < 2 ^ k + 2 ^ k * ys.foldr (fun w n => w + 2 ^ k * n) 0 := by omega
        _ = 2 ^ k * (ys.foldr (fun w n => w + 2 ^ k * n) 0 + 1) := by ring
        _ ≤ 2 ^ k * 2 ^ (k * ys.length) := by gcongr; omega
    simpa only [List.foldr_cons, List.length_cons, Nat.mul_succ, pow_add] using
      key.trans_eq (Nat.mul_comm (2 ^ k) (2 ^ (k * ys.length)))

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {src : E → I.Loc → Prop}

section Preserve

variable {F : Type} {H : Exec I F} {ρ : E → Nat} {σ : F → Nat} (f : E → F)

/-- Every source of an old read is old. A growing event set needs
preservation of comparisons, never numerical equality of ranks. -/
theorem latest (same : ∀ a b, ρ a < ρ b ↔ σ (f a) < σ (f b))
    (late : ∀ w, H.Writes w → ∀ r, σ w < σ (f r) → ∃ a, w = f a)
    (reads : ∀ e, H.Reads (f e) ↔ G.Reads e) (init : ∀ e, H.IsInit (f e) ↔ G.IsInit e)
    (writes : ∀ e, H.Writes (f e) ↔ G.Writes e) (fp : ∀ e, H.fp (f e) = G.fp e)
    (r : E) (w : F) (l : I.Loc) :
    Gen.Latest H σ w l (f r) ↔ ∃ a, w = f a ∧ Gen.Latest G ρ a l r := by
  have loc (e) : H.In (f e) l ↔ G.In e l := by rw [Exec.In,fp]; rfl
  constructor
  · rintro ⟨hr,hi,hl,hw,hm,hlt,hmax⟩
    obtain ⟨a,rfl⟩ := late w hw r hlt
    refine ⟨a,rfl,(reads _).mp hr,mt (init _).mpr hi,(loc _).mp hl,(writes _).mp hw,(loc _).mp hm,
      (same _ _).mpr hlt,?_⟩
    intro z hz hz' hz''
    have h := hmax _ ((writes _).mpr hz) ((loc _).mpr hz') ((same _ _).mp hz'')
    exact le_of_not_gt (fun h' => not_lt_of_ge h ((same _ _).mp h'))
  · rintro ⟨a,rfl,hr,hi,hl,hw,hm,hlt,hmax⟩
    refine ⟨(reads _).mpr hr,mt (init _).mp hi,(loc _).mpr hl,(writes _).mpr hw,(loc _).mpr hm,
      (same _ _).mp hlt,?_⟩
    intro z hz hz' hz''
    obtain ⟨b,rfl⟩ := late z hz r hz''
    have h := hmax _ ((writes _).mp hz) ((loc _).mp hz') ((same _ _).mpr hz'')
    exact le_of_not_gt (fun h' => not_lt_of_ge h ((same _ _).mpr h'))

/-- Reuse an old Returns proof across an embedding of events that preserves
footprints, values and space. The number's width bound transfers because the
space is preserved. -/
theorem keep {src' : F → I.Loc → Prop} {ls : List I.Loc} {v : Val}
    (space : H.space = G.space)
    (fp : ∀ w, H.fp (f w) = G.fp w) (wv : ∀ w, H.wv (f w) = G.wv w)
    (sources : ∀ w l, src' w l ↔ ∃ a, w = f a ∧ src a l)
    (ret : G.Returns src ls v) : H.Returns src' ls v := by
  rcases ret with ⟨ho,w,l,hw,hv⟩ | ⟨⟨n,hn,hb⟩,parts⟩
  · exact .inl ⟨ho,f w,l,(sources _ _).mpr ⟨w,rfl,hw⟩,hv.trans (wv w).symm⟩
  refine .inr ⟨⟨n,hn,by rwa [space]⟩,fun w l hs => ?_⟩
  obtain ⟨a,rfl,h⟩ := (sources w l).mp hs
  rw [wv,fp,space]
  exact parts _ _ h

#print axioms latest
#print axioms keep

end Preserve

/-- The first attempt of a folded CAS loop leaves every bit that can be
tested unchanged. A value outside the comparator's width is truncated. -/
theorem retry {b c x k : Nat} {e : Cond} (still : b = c ∨ e.eval (.num b) = some true) (small : x < 2 ^ (8 * k)) :
    ((Upd.cas [b, c] k e).eval (.num x)).getD (.num x) = .num x := by
  simp only [Upd.eval, Nat.mod_eq_of_lt small]
  cases he : e.eval (.num x) with
  | none => rfl
  | some yes =>
    cases yes
    · by_cases h : x = b
      · subst h; rcases still with rfl | h <;> simp_all [AtomOp.apply]
      · simp [AtomOp.apply, h]
    · rfl

#print axioms retry

end Lachesis.Realizable
