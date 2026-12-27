import Kernels.DeepSeekRouter.Global

/-! # Final words from their component stores

The packed record has two different writers in the event graph, even
though a single lane publishes both halves. Use the byte argument of
TopK.Final, generalized to a mapped heap. -/

namespace Lachesis.Router
open Front Exec

section
variable {I : Ids} {E : Type} {G : Exec I E}

def Byte (G : Exec I E) (w : E) (l : I.Loc) (b : Nat) : Prop :=
  ∃ i m : Nat, (G.fp w)[i]? = some l ∧ G.wv w = .num m ∧ b = m / 256 ^ i % 256

/-- Write `w` is the last at `l` and left `b` there. -/
def Stands (G : Exec I E) (l : I.Loc) (b : Nat) : Prop := ∃ w, G.Writes w ∧ G.In w l ∧ (G.fp w).Nodup ∧ Byte G w l b ∧ ∀ w', G.Writes w' → G.In w' l → w' = w ∨ G.co w' w

/-- **A word whose bytes stand** ends as their number, and as no other. -/
theorem ends_word (ha : G.Admitted) {ls : List I.Loc} (h8 : ∀ l ∈ ls, (G.space l).bits = 8) {v : Nat} (hv : v < 256 ^ ls.length) (hs : ∀ i l, ls[i]? = some l → Stands G l (v / 256 ^ i % 256)) : ∀ x, Ends G ls x ↔ x = v := by
  have src {i : Nat} {l : I.Loc} (hi : ls[i]? = some l) : ∃ w, (∀ e, (l ∈ ls ∧ G.Writes e ∧ G.In e l ∧ ∀ e', G.Writes e' → G.In e' l → ¬G.co e e') ↔ e = w) ∧ (G.fp w).Nodup ∧ Byte G w l (v / 256 ^ i % 256) := by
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
end

namespace History
variable {g : Gate} {S : Launches} {a b : Launched} (H : History g S a b)
  {x : Arr} {o n i v : Nat}

structure Stored (x : Arr) (o n v : Nat) : Prop where
  size : o+n ≤ x.bytes g a.ℓ
  witness : ∃ w, H.X.Writes w ∧ H.X.fp w = spanBytes a.ℓ x o n ∧ H.X.wv w = .num v ∧
    ∀ e, H.X.Writes e → H.X.Overlap e w → e ≠ w → H.X.co e w

variable {H}
theorem Stored.stands (h : H.Stored x o n v) {j : Nat} (hj : j < n) :
    Stands H.X (none,arrayLoc a.ℓ x (o+j)) (v / 256 ^ j % 256) := by
  obtain ⟨w,wr,fp,val,last⟩ := h.witness
  have read : (H.X.fp w)[j]? = some (none,arrayLoc a.ℓ x (o+j)) := by
    rw [fp,spanBytes,List.getElem?_map,List.getElem?_range hj]; rfl
  have hit : H.X.In w (none,arrayLoc a.ℓ x (o+j)) := List.mem_of_getElem? read
  exact ⟨w,wr,hit,fp.symm ▸ H.nodup h.size,⟨_,_,read,val,rfl⟩,fun e he hl =>
    or_iff_not_imp_left.mpr (last e he ⟨_,hl,hit⟩)⟩

theorem final_bytes (size : n = if x = .weight then 2 else 4)
    (bound : n*i+n ≤ x.bytes g a.ℓ) (hv : v < 256^n)
    (each : ∀ j < n, Stands H.X (none,arrayLoc a.ℓ x (n*i+j)) (v / 256 ^ j % 256)) :
    Final a.ℓ H.X x i v := by
  obtain ⟨ls,hb,eq⟩ := H.span_at bound
  simp only [Final,← size]
  refine ⟨ls,hb,?_⟩
  rw [eq]
  apply ends_word H.ok (fun _ h => H.global_bits h) (by simpa [spanBytes])
  intro j l hj
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  simp only [spanBytes,List.length_map,List.length_range] at lt
  rw [spanBytes,List.getElem?_map,List.getElem?_range lt] at hj
  cases hj
  exact each _ lt

theorem Stored.final (h : H.Stored x (n*i) n v) (size : n = if x = .weight then 2 else 4)
    (hv : v < 256^n) : Final a.ℓ H.X x i v :=
  final_bytes size h.size hv (fun _ j => h.stands j)

theorem packed {e w : Nat} (he : e < 65536) (hw : w < 65536)
    (lo : H.Stored .packed (4*i) 2 w) (hi : H.Stored .packed (4*i+2) 2 e) :
    Final a.ℓ H.X .packed i (w + 65536 * e) := by
  apply final_bytes (n := 4) rfl (by have := hi.size; omega) (by norm_num; omega)
  intro j hj
  interval_cases j
  · convert lo.stands (j:=0) (by decide) using 1
    norm_num; omega
  · convert lo.stands (j:=1) (by decide) using 1
    norm_num; omega
  · convert hi.stands (j:=0) (by decide) using 1
    norm_num; omega
  · convert hi.stands (j:=1) (by decide) using 1
    norm_num; omega

end History
end Lachesis.Router
#print axioms Lachesis.Router.History.packed
