import Kernels.MoeDispatch.Sanitize.Unique

/-! # All uses of the payload arrays, ordered by launch group

At one destination, dispatch writes go through acquire before the
local sanitize and expert grids. The reverse direction uses the
combine exchange to protect a byte even when the next stride moves
it to a different sender.
-/

namespace Lachesis.Dispatch.RowWrites
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H}
    {q z : Nat} {e f : H.E}
    (W : RowWrites F) (U : Fences F) (hq : q < 8)
    (lo : At.payload C.capacity ≤ z) (hi : z < At.array C.capacity C.capacity 4)
    (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte q z))
include W U hq lo hi wr ni hit

private theorem input_before {t : S.Thread} {i k x}
    (ev : H.X.ev f = .own t (t,i) k (.acc x)) (pl : H.X.Plain f) (gf : H.X.proxy f = .generic)
    (local_ : t.1.val/8%6 = 1 ∨ t.1.val%8 = q ∧ 2 ≤ t.1.val/8%6)
    (lt : H.X.launchAt e/8 < t.1.val/8) : e ≠ f ∧ H.X.Cause e f := by
  obtain ⟨u,_,_,_,_,he,h⟩ := W.input hq lo hi wr ni hit
  rw [H.own_launch he] at lt
  have tu : H.X.thOf e = some u := by simp [thOf,he]
  have tt : H.X.thOf f = some t := by simp [thOf,ev]
  have ge := proxy_own he
  have ne := H.prior_ne tu tt (by omega)
  refine ⟨ne,.inl ?_⟩
  rcases h with ⟨hk,published⟩|⟨hk,ru,_⟩
  · by_cases rank : t.1.val%8 = q ∧ 2 ≤ t.1.val/8%6
    · exact U.delivered (Nat.mod_lt _ (by decide)) hq published tt rank.1
        (by unfold launch; omega) pl ge gf ne
    exact U.reuse_dispatch (Nat.mod_lt _ (show 0 < 8 by decide)) hq
      (Nat.mod_lt t.1.val (by decide)) tu (by unfold launch; omega) published tt rfl
      (by unfold launch; omega) pl ge gf ne
  by_cases past : u.1.val/48 < t.1.val/48
  · exact U.reuse (j := u.1.val/48) hq (Nat.mod_lt t.1.val (by decide))
      tu ru (by unfold launch; omega) tt rfl (by unfold launch; omega) pl ge gf ne
  exact H.stream_proxy tu tt (by omega) (by omega) (.inr (by omega)) pl gf

theorem input_le (wf : H.X.Writes f) (nf : ¬H.X.IsInit f) (hf : H.X.In f (byte q z))
    (le : H.X.launchAt e/8 ≤ H.X.launchAt f/8)
    (same : H.X.launchAt e/8 = H.X.launchAt f/8 → H.X.launchAt e/8%6 = 1 → e = f) :
    e = f ∨ (e ≠ f ∧ H.X.Cause e f) := by
  obtain ⟨t,_,_,_,_,ev,h⟩ := W.input hq lo hi wf nf hf
  rw [H.own_launch ev] at le same
  rcases le.eq_or_lt with eq|lt
  · left
    obtain ⟨u,_,_,_,_,he,g⟩ := W.input hq lo hi wr ni hit
    rw [H.own_launch he] at eq same
    rcases g with ⟨hk,_⟩|⟨hk,ru,au⟩
    · exact same eq hk
    rcases h with ⟨tk,_⟩|⟨tk,rt,at_⟩
    · omega
    exact Sanitize.once (j := u.1.val/48) hq (by unfold launch; omega)
      (by unfold launch; omega) au at_ wr wf hit hf
  refine .inr (W.input_before U hq lo hi wr ni hit ev (by simp [Plain,tcgen05,issueOf,ev]) (proxy_own ev) ?_ lt)
  rcases h with ⟨tk,_⟩|⟨tk,rt,_⟩
  · exact .inl tk
  exact .inr ⟨rt,tk.ge⟩

theorem input_order (wf : H.X.Writes f) (nf : ¬H.X.IsInit f) (hf : H.X.In f (byte q z))
    (ne : e ≠ f)
    (same : H.X.launchAt e/8 = H.X.launchAt f/8 → H.X.launchAt e/8%6 = 1 → e = f) :
    H.X.Cause e f ∨ H.X.Cause f e := by
  rcases le_total (H.X.launchAt e/8) (H.X.launchAt f/8) with le|le
  · exact .inl (((W.input_le U hq lo hi wr ni hit wf nf hf le same).resolve_left ne).2)
  exact .inr (((W.input_le U hq lo hi wf nf hf wr ni hit le
    (fun eq h => (same eq.symm (by rwa [← eq])).symm)).resolve_left ne.symm).2)

theorem input_read {j i k} {t : S.Thread} {fp v}
    (idx : t.1.val = launch j 3 q)
    (ev : H.X.ev f = .own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩)) :
    (H.X.launchAt e/48 ≤ j → e ≠ f ∧ H.X.Cause e f) ∧
    (j < H.X.launchAt e/48 → H.X.Cause f e) := by
  obtain ⟨u,_,_,_,_,he,h⟩ := W.input hq lo hi wr ni hit
  have hk : u.1.val/8%6 = 1 ∨ u.1.val/8%6 = 2 := h.imp And.left And.left
  unfold launch at idx
  constructor
  · intro le
    rw [H.own_launch he] at le
    exact W.input_before U hq lo hi wr ni hit ev (by simp [Plain,tcgen05,issueOf,ev]) (proxy_own ev) (.inr (by omega))
      (by rw [H.own_launch he]; omega)
  intro lt
  rw [H.own_launch he] at lt
  have tu : H.X.thOf e = some u := by simp [thOf,he]
  have tt : H.X.thOf f = some t := by simp [thOf,ev]
  exact .inl (U.reuse (j := j) hq (Nat.mod_lt u.1.val (by decide)) tt (by omega)
    (by unfold launch; omega) tu rfl (by unfold launch; omega)
    (by simp [Plain,tcgen05,issueOf,he]) (proxy_own ev) (proxy_own he)
    (H.prior_ne tt tu (by omega)))

end Lachesis.Dispatch.RowWrites

#print axioms Lachesis.Dispatch.RowWrites.input_order
