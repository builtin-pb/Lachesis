import Kernels.MegaMoeEightGpus.FarewellCount
import Proofs.Kit.Phase

/-! # The global meeting counter at byte 3080

Work with a coherence interval of increments, possibly cut just before
the first reset. The writes starting the interval may be the initial
bytes or a reset of a previous call. Both the relaxed reductions and
the returning atomic are increments in this order. -/

namespace Lachesis.TopkMask
open Exec Classical

variable {I : Ids} {E : Type} {G : Exec I E} {A : Finset E} {fp : List I.Loc}
   {a b x y r : E}

/-- The interval starts at zero and is short enough to count exactly. -/
structure Counter (G : Exec I E) (fp : List I.Loc) (A : Finset E) : Prop extends
    G.CountedOver fp A where
  width : (fp.map fun l => (G.space l).bits).sum = 32
  small : A.card ≤ 318
  start : ∀ a ∈ A, (∀ l w, G.rf w l a → w ∉ A) → G.rv a = .num 0
  inc : ∀ a ∈ A, ∀ n, G.rv a = .num n → G.wv a = .num ((n + 1) % 2 ^ 32)

namespace Counter
variable (C : Counter G fp A) (h : G.Admitted)
include C h

theorem reads (ha : a ∈ A) : G.rv a = .num (G.rank A a) := by
  have all := CountedOver.count h C.toCountedOver
    (P := fun S v => v = .num (S.card % 2 ^ 32))
    (fun S _ hv => ⟨_, hv, by rw [C.width]; exact Nat.mod_lt _ (by decide)⟩)
    (fun a ha h0 => C.start a ha h0) (fun b hb hv => ?_)
  · have lt : G.rank A a < 2 ^ 32 :=
      (MbWord.rank_lt_card ha h).trans_le (C.small.trans (by decide))
    exact (all a ha).trans (congrArg Val.num (Nat.mod_eq_of_lt lt))
  · have ne : b ∉ A.filter (G.co · b) := fun hm => h.wf.co_irrefl b (Finset.mem_filter.mp hm).2
    rw [C.inc b hb _ hv, Finset.card_insert_of_notMem ne, Nat.mod_add_mod]

theorem increment (ha : a ∈ A) : G.wv a = .num (G.rank A a + 1) := by
  have bound := C.small
  have lt := MbWord.rank_lt_card ha h
  rw [C.inc a ha _ (C.reads h ha), Nat.mod_eq_of_lt (by omega)]

/-- Two tickets compare in coherence order. Initial values or increments
from previous launches are outside A and do not contribute to the rank. -/
theorem co_iff (ha : a ∈ A) (hb : b ∈ A) : G.co a b ↔ G.rank A a < G.rank A b := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil fp C.ne
  have at_ {d} (hd : d ∈ A) : G.In d l := (C.toCountedOver.mem_fp hd).2 hl
  have mono {d e} (hd : d ∈ A) (he : e ∈ A) (hde : G.co d e) : G.rank A d < G.rank A e := by
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun sup => ?_⟩
    · obtain ⟨hz, hzd⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz, h.wf.co_trans _ _ _ hzd hde ⟨l, at_ hz, at_ he⟩⟩
    · exact h.wf.co_irrefl d (Finset.mem_filter.mp (sup (Finset.mem_filter.mpr ⟨hd, hde⟩))).2
  refine ⟨mono ha hb, fun lt => ?_⟩
  have ne : a ≠ b := fun eq => (ne_of_lt lt) (congrArg _ eq)
  exact (h.wf.co_total _ _ (C.rmw _ ha).2.1 (C.rmw _ hb).2.1 ⟨l, at_ ha, at_ hb⟩ ne).resolve_right
    (fun co => (not_lt_of_ge lt.le) (mono hb ha co))

theorem unique (ha : a ∈ A) (hb : b ∈ A) (eq : G.rank A a = G.rank A b) : a = b := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil fp C.ne
  by_contra ne
  rcases h.wf.co_total _ _ (C.rmw _ ha).2.1 (C.rmw _ hb).2.1
      ⟨l, (C.toCountedOver.mem_fp ha).2 hl, (C.toCountedOver.mem_fp hb).2 hl⟩ ne with co | co
  · exact (C.co_iff h ha hb |>.mp co).ne eq
  · exact (C.co_iff h hb ha |>.mp co).ne eq.symm

theorem all_tickets (i : Nat) (hi : i < A.card) : ∃ a ∈ A, G.rank A a = i := by
  have maps : ∀ a ∈ A, G.rank A a ∈ Finset.range A.card :=
    fun a ha => Finset.mem_range.mpr (MbWord.rank_lt_card ha h)
  obtain ⟨a, ha, e⟩ := Finset.surj_on_of_inj_on_of_card_le (fun a _ => G.rank A a) maps
    (fun _ _ ha hb he => C.unique h ha hb he) (by simp) i (Finset.mem_range.mpr hi)
  exact ⟨a, ha, e.symm⟩

/-- K915 followed by K923. The acquire is after the read of the
winning mark. Every preceding mark can be the release side. -/
theorem exit_sync (ha : a ∈ A) (hb : b ∈ A) (lt : G.rank A a < G.rank A b)
    (hab : G.MorallyStrong a b) (hx : G.RelPattern x a) (hy : G.AcqPattern b y)
    (hxy : G.MorallyStrong x y) (ne : x ≠ y) : G.Sync x y :=
  ⟨.inr ⟨a, b, hx, .inr ⟨C.toCountedOver.chain h a ha b hb ((C.co_iff h ha hb).2 lt), hab⟩,
    hy⟩, hxy, ne⟩

/-- For a polling read the last hop is from the source increment to
the load itself. It may already have seen one or two later marks. -/
theorem poll_sync (ha : a ∈ A) (hb : b ∈ A) (le : G.rank A a ≤ G.rank A b)
    (src : G.ReadsFrom b r) (atomic : G.AtomicWith b r)
    (har : G.MorallyStrong a r) (hx : G.RelPattern x a) (hy : G.AcqPattern r y)
    (hxy : G.MorallyStrong x y) (ne : x ≠ y) : G.Sync x y := by
  have order : a = b ∨ G.co a b := le.eq_or_lt.imp (C.unique h ha hb) (C.co_iff h ha hb).2
  exact ⟨.inr ⟨a, r, hx, .inr ⟨C.toCountedOver.chain_read h ha hb order src atomic, har⟩, hy⟩,
    hxy, ne⟩

end Counter
end Lachesis.TopkMask
