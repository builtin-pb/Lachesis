import Kernels.TopK.Ca
import Kernels.TopK.Wh
import Kernels.TopK.PathA
import Kernels.TopK.Engine

/-! # Rows of at most 16,384 scores -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem Once.br' {e : Env Reg Loc} {M0 : Mem} {Inp D : Loc → Prop} {b c w : Nat} {T0 T1 : Tree} (h0 : w = 0 → Once e M0 Inp D b c T0) (h1 : w ≠ 0 → Once e M0 Inp D b c T1) : Once e M0 Inp D b c (br w T0 T1) := by
  unfold br; split
  · exact h0 ‹_›
  · exact h1 ‹_›
theorem Once.act' {e : Env Reg Loc} {M0 : Mem} {Inp D : Loc → Prop} {b c : Nat} {a : Act} {K : List Nat → Tree} (ha : a.isCopy = false) (h : ∀ as, a.told e M0 Inp as → Once e M0 Inp D (b + if a.isBar = true then 1 else 0) (c + a.clus) (K as)) : Once e M0 Inp D b c (.act a K) :=
  ⟨fun h' => (by rw [ha] at h'; cases h'), h⟩

theorem once_low (h : Setup k d) (t : Thread k) (hlen : ¬(16384 : Int) < toInt 32 (length k (rw_ k t.1))) {D : Loc → Prop} {F : Nat} :
    Once (env k d t) (mem0 k d) (Given k) D 0 0 (T0 (k := k) (t := t) F) := by
  unfold T0
  refine Once.act' rfl fun as hs => ?_
  obtain ⟨fps, h1, h2, h3⟩ := h.load_len t rfl
  have := hs.2 fps h1 h3
  rw [h2] at this
  cases this
  refine Once.br' (fun _ => Once.br' (fun _ => ca34 _ _ _ _ _ _ _ _ _ _) fun _ => ca9460 _ _ _ _ _ _) fun _ => ?_
  refine Once.br' (fun _ => Once.br' (fun _ => ?_) fun _ => ca9460 _ _ _ _ _ _) fun hb => ?_
  · refine Once.act' rfl fun _ _ => Once.br' (fun _ => Once.act' rfl fun _ _ => Once.act' rfl fun _ _ => ?_) fun _ => ?_
    all_goals exact ca62 _ _ _ _ _ _ _ _
  · rw [a_gts, ind_ne] at hb
    exact absurd hb hlen

theorem whole_all (h : Setup k d) (t : Thread k) (F : Nat) : Whole (env k d t) (Rg k t) (T0 (k := k) (t := t) F) := wh0 h F
end Lachesis.TopK
