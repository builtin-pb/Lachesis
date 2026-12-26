import Kernels.FA4Causal.Words12

/-! # Warp 12 multiplies

A script wrote the steps. Lines 742-815 are done once; 816-973 begin a tile (`first12`), 978-1215 are one more block of keys (`more12`, `more12'`), 1216-1328 its last sums (`last12`), 1329-1373 the answer (`next12`).
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World} {m : Nat}

def held12 (k : KLaunch) (q : Call) (t : Thread k) : Regs :=
  [(623, q.pairs / q.group), (624, q.heads), (625, q.blocks), (627, 0), (643, 136316048), (647, (k.arg 22).field 8 1), (648, (k.arg 22).field 9 1), (676, wd (((q.keys : Int) + 127) / 128)), (680, AluOp.apply (.sub 32) [q.keys, q.queries]),
   (677, adr 8), (678, adr 104), (679, adr 120), (681, adr 88), (682, adr 152), (683, adr 2344), (684, adr 24),
   (17, (k.arg 20).field 8 1), (18, (k.arg 20).field 9 1), (19, (k.arg 20).field 4 4), (23, (k.arg 22).field 4 4), (24, q.group * q.blocks), (25, (k.arg 24).field 8 1), (26, (k.arg 24).field 9 1), (27, (k.arg 24).field 4 4),
   (30, adr 0), (36, wp t), (59, adr 16), (68, adr 80), (77, adr 112), (78, adr 96), (87, adr 144), (119, adr 2336), (136, adr 2352)]
/-- The descriptors of the queries of half `u`. -/
def qs (u : Nat) : Regs := [(634, dQ u 0), (636, dQ u 1), (637, dQ u 2), (638, dQ u 3), (639, dQ u 4), (640, dQ u 5), (641, dQ u 6), (642, dQ u 7)]
/-- Where a tile begins: the block's tile `i`, after `G` blocks of keys and `P` tiles of keys and values. -/
def regs12 (k : KLaunch) (q : Call) (t : Thread k) (i L G P : Nat) : Regs := [(666, q.tileX L), (685, i % 2), (689, i % 2), (688, G % 2), (687, P % 3), (686, P / 3 % 2)] ++ qs 1 ++ held12 k q t
/-- In a tile, tile `Q` of keys and values next. -/
def keys12 (k : KLaunch) (q : Call) (t : Thread k) (i G Q : Nat) : Regs := [(770, Q % 3), (772, Q / 3 % 2), (688, G % 2), (685, i % 2), (689, i % 2)] ++ held12 k q t

set_option maxHeartbeats 2000000 in
theorem first12 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 12) {c i n P : Nat} {F : List Entry} (hP : 2 * W.K k q c i = P) (hL : W.block k c i < q.nblocks)
    (cont : ∀ m, Go k d q t n 972 m ([(703, wd (q.reach (W.block k c i))), (718, 0), (742, 128)] ++ qs 1 ++ keys12 k q t i (W.K k q c i) (P + 1)) F) :
    Go k d q t (n + 200) 816 m (regs12 k q t i (W.block k c i) (W.K k q c i) P) (part12 k q c W 12 (ln t) i 0 ++ F) := by
  have T := h.text t
  unfold part12 done_
  simp only [Nat.add_zero, hP]
  simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, eight_eq, six_eq, two_eq]
  generalize W.K k q c i = G at *
  generalize W.block k c i = L at *
  refine Go.seg h 14 [666, 685, 689, 688, 687, 686, 634, 636, 637, 638, 639, 640, 641, 642, 623, 624, 625, 627, 643, 647, 648, 676, 680, 677, 678, 679, 681, 682, 683, 684, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 59, 68, 77, 78, 87, 119, 136] [816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829] [703] rfl (by decide +kernel) ?_
  rintro f ⟨e816, e817, e818, e819, e820, e821, e822, e823, e824, e825, e826, e827, e828, e829, -⟩
  rw [show ([703].map fun r => (r, f r)) = [(703, f 703)] from rfl, reach_wd h rfl (ceil128 (span_wd h hL rfl rfl e816 e817 e818) (span_fits h).1 e819 e820 e821 e822 e823 e824 e825 e826 e827 e828) e829]
  refine Go.wait h rfl rfl (opd_adr (o := 0) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := i + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_full (P)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kFull ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P)).1 rfl (st_odd1 (P)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl15 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr15 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_kAtA (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc1 (kAt_lt (P))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc2 _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc3 _) ?_
  refine Go.shfl h (f := fun _ => descK (kAt (P % 3))) rfl rfl (by decide) rfl (Nat.mod_eq_of_lt (lt_trans (descKV_lt (Nat.mod_lt _ (by decide))).1 (by decide))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.shfl h (f := fun _ => 0) rfl rfl (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.at hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := hiDesc) rfl ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 0) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 0) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 0) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack0 (Nat.mod_lt _ (by decide))) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 1) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 1) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 1) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 2) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 2) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 2) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 3) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 3) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 3) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 4) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 4) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 4) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 5) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 5) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 5) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 6) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 6) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 6) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 7) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 7) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 7) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.score h (u := 0) (i := 0) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 1) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 2) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 3) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 4) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 5) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 6) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 7) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.keep (b' := [(703, wd (q.reach L)), (718, 0), (715, descK (kAt (P % 3))), (706, adr (8 * (P % 3))), (685, i % 2), (689, i % 2), (688, G % 2), (687, P % 3), (686, P / 3 % 2)] ++ qs 0 ++ held12 k q t) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 80) (n := 0) rfl rfl (by decide)) (by decide) rfl ?_
  refine Go.wait h rfl rfl (opd_adr (o := 8) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := i + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 128) rfl ?_
  refine Go.shfl h (f := fun _ => 128) rfl rfl (by decide) rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.at hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := hiDesc) rfl ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 0) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 0) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 0) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack0 (Nat.mod_lt _ (by decide))) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 1) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 1) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 1) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 2) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 2) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 2) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 3) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 3) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 3) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 4) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 4) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 4) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 5) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 5) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 5) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 6) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 6) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 6) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 7) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 7) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 7) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.score h (u := 1) (i := 0) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 1) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 2) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 3) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 4) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 5) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 6) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 7) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.keep (b' := [(703, wd (q.reach L)), (718, 0), (742, 128), (706, adr (8 * (P % 3))), (685, i % 2), (689, i % 2), (688, G % 2), (687, P % 3), (686, P / 3 % 2)] ++ qs 1 ++ held12 k q t) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 88) (n := 0) rfl rfl (by decide)) (by decide) rfl ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 8 * ((P) % 3)) (n := 56) (o' := kUsed ((P) % 3)) rfl (by unfold kUsed; omega) (by omega)) (st_ok (P)).2.1 rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next6 (P)) ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((cont _).mono (by omega))

set_option maxHeartbeats 2000000 in
/-- The first half of a further block of keys, up to its first scores. -/
theorem more12 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 12) {i n G Q j s0 : Nat} {acc : Bool} {v0 v1 : Nat} {F : List Entry}
    (cont : ∀ m, Go k d q t n 1098 m ([(774, acc.toNat), (775, v0), (776, v1), (718, 0), (822, descK (kAt ((Q + 1) % 3))), (791, descV (kAt (Q % 3))), (778, adr (8 * (Q % 3))), (813, adr (8 * ((Q + 1) % 3))), (809, (Q + 1) % 3), (811, (Q + 1) / 3 % 2), (742, 128)] ++ qs 0 ++ keys12 k q t i G Q) F) :
    Go k d q t (n + 160) 978 m ([(774, acc.toNat), (775, v0), (776, v1), (718, 0), (742, 128)] ++ qs 1 ++ keys12 k q t i G Q)
      ([⟨i + 1, j, 0, .wait (kFull (Q % 3)) (odd (Q / 3 + 1))⟩, ⟨i + 1, j, 1, .fence .tcAfter⟩] ++ weigh W 12 (ln t) i j 2 0 (Q % 3) G acc 992 993 995 996 true ++
       [⟨i + 1, j, 20, .wait (kFull ((Q + 1) % 3)) (odd ((Q + 1) / 3 + 1))⟩, ⟨i + 1, j, 21, .fence .tcAfter⟩, ⟨i + 1, j, 22, .shfl 1044 (fun _ => descK (kAt ((Q + 1) % 3))) 0⟩, ⟨i + 1, j, 23, .elect 1046⟩] ++ eight W 12 (ln t) i j s0 0 ((Q + 1) % 3) ++ F) := by
  have T := h.text t
  unfold weigh
  simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, eight_eq, six_eq, two_eq]
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_full (Q)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kFull ((Q) % 3)) (n := 0) rfl rfl (by have := (st_ok (Q)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (Q)).1 rfl (st_odd1 (Q)) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.wait h rfl rfl (opd_adr (o := 96) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := G + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl15 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr15 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_kAtA (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc1 (kAt_lt (Q))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc2 _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc3' _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 64 + 128 * 0) rfl ?_
  refine Go.shfl h (f := fun _ => 64 + 128 * 0) rfl rfl (by decide) rfl rfl ?_
  refine Go.shfl h (f := fun _ => descV (kAt ((Q) % 3))) rfl rfl (by decide) rfl (Nat.mod_eq_of_lt (lt_trans (descKV_lt (Nat.mod_lt _ (by decide))).2 (by decide))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 256 + 128 * 0) rfl ?_
  refine Go.shfl h (f := fun _ => 256 + 128 * 0) rfl rfl (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.at hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 136381584) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := hiDesc) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack0 (Nat.mod_lt _ (by decide))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (flag_ne acc) ?_
  refine Go.sum1 h (u := 0) (i := 0) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (flag_acc _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 1) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 2) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 3) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 4) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 5) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 112) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := G + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_step (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 6) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_step (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 7) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next6 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_full (Q + 1)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kFull ((Q + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (Q + 1)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (Q + 1)).1 rfl (st_odd1 (Q + 1)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl15 (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr15 (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_kAtA (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc1 (kAt_lt (Q + 1))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc2 _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc3 _) ?_
  refine Go.shfl h (f := fun _ => descK (kAt ((Q + 1) % 3))) rfl rfl (by decide) rfl (Nat.mod_eq_of_lt (lt_trans (descKV_lt (Nat.mod_lt _ (by decide))).1 (by decide))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.at hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := hiDesc) rfl ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 0) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 0) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 0) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack0 (Nat.mod_lt _ (by decide))) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 1) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 1) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 1) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 2) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 2) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 2) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 3) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 3) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 3) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 4) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 4) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 4) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 5) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 5) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 5) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 6) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 6) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 6) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 1) (i := 7) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_down (i := 7) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 0) (i := 7) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.score h (u := 0) (i := 0) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 1) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 2) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 3) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 4) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 5) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 6) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 0) (i := 7) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((cont _).mono (by omega))

set_option maxHeartbeats 2000000 in
/-- The second. -/
theorem more12' (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 12) {i n G Q j s0 : Nat} {acc : Bool} {v0 v1 : Nat} {F : List Entry}
    (cont : ∀ m, Go k d q t n 1211 m ([(775, v0), (776, v1), (718, 0), (742, 128)] ++ qs 1 ++ keys12 k q t i (G + 1) (Q + 1 + 1)) F) :
    Go k d q t (n + 200) 1098 m ([(774, acc.toNat), (775, v0), (776, v1), (718, 0), (822, descK (kAt ((Q + 1) % 3))), (791, descV (kAt (Q % 3))), (778, adr (8 * (Q % 3))), (813, adr (8 * ((Q + 1) % 3))), (809, (Q + 1) % 3), (811, (Q + 1) / 3 % 2), (742, 128)] ++ qs 0 ++ keys12 k q t i G Q)
      (done_ W 12 (ln t) i j 32 1098 (scored 0) ++ weigh W 12 (ln t) i j 34 1 (Q % 3) G acc 1105 0 1107 1108 false ++ done_ W 12 (ln t) i j 52 1140 (kUsed (Q % 3)) ++ [⟨i + 1, j, 54, .elect 1145⟩] ++ eight W 12 (ln t) i j s0 1 ((Q + 1) % 3) ++
       done_ W 12 (ln t) i j 64 1197 (scored 1) ++ done_ W 12 (ln t) i j 66 1201 (kUsed ((Q + 1) % 3)) ++ F) := by
  have T := h.text t
  unfold weigh done_
  simp only [Bool.false_eq_true]
  simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, eight_eq, six_eq, two_eq]
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 80) (n := 0) rfl rfl (by decide)) (by decide) rfl ?_
  refine Go.wait h rfl rfl (opd_adr (o := 104) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := G + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 64 + 128 * 1) rfl ?_
  refine Go.shfl h (f := fun _ => 64 + 128 * 1) rfl rfl (by decide) rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 256 + 128 * 1) rfl ?_
  refine Go.shfl h (f := fun _ => 256 + 128 * 1) rfl rfl (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.at hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 136381584) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := hiDesc) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack0 (Nat.mod_lt _ (by decide))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (flag_ne acc) ?_
  refine Go.sum1 h (u := 1) (i := 0) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (flag_acc _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 1) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 2) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 3) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 4) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 5) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 120) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := G + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_step (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 6) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_step (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 7) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.keep (b' := [(774, acc.toNat), (775, v0), (776, v1), (718, 0), (822, descK (kAt ((Q + 1) % 3))), (778, adr (8 * (Q % 3))), (813, adr (8 * ((Q + 1) % 3))), (809, (Q + 1) % 3), (811, (Q + 1) / 3 % 2), (742, 128)] ++ qs 0 ++ keys12 k q t i G Q) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 8 * ((Q) % 3)) (n := 56) (o' := kUsed ((Q) % 3)) rfl (by unfold kUsed; omega) (by omega)) (st_ok (Q)).2.1 rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.at hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := hiDesc) rfl ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 0) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 0) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 0) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack0 (Nat.mod_lt _ (by decide))) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 1) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 1) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 1) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 2) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 2) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 2) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 3) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 3) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 3) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 4) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 4) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 4) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 5) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 5) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 5) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 6) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 6) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 6) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.unpk h rfl rfl rfl (dQ_lo (u := 0) (i := 7) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_up (i := 7) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_add (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 7) (by decide) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dK_pack (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.score h (u := 1) (i := 0) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 1) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 2) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 3) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 4) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 5) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 6) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.score h (u := 1) (i := 7) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl ?_
  refine Go.keep (b' := [(774, acc.toNat), (775, v0), (776, v1), (718, 0), (822, descK (kAt ((Q + 1) % 3))), (778, adr (8 * (Q % 3))), (813, adr (8 * ((Q + 1) % 3))), (809, (Q + 1) % 3), (811, (Q + 1) / 3 % 2), (742, 128)] ++ qs 1 ++ keys12 k q t i G Q) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 88) (n := 0) rfl rfl (by decide)) (by decide) rfl ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 8 * ((Q + 1) % 3)) (n := 56) (o' := kUsed ((Q + 1) % 3)) rfl (by unfold kUsed; omega) (by omega)) (st_ok (Q + 1)).2.1 rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next6 (Q + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (turn G) ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((cont _).mono (by omega))

set_option maxHeartbeats 2000000 in
/-- After the last block of keys: the last sums. -/
theorem last12 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 12) {i n G Q j : Nat} {acc : Bool} {F : List Entry}
    (cont : ∀ m, Go k d q t n 1329 m ([(685, i % 2), (689, i % 2), (688, G % 2), (687, (Q + 1) % 3), (686, (Q + 1) / 3 % 2)] ++ qs 1 ++ held12 k q t) F) :
    Go k d q t (n + 200) 1216 m ([(774, acc.toNat)] ++ qs 1 ++ keys12 k q t i G Q)
      (done_ W 12 (ln t) i j 0 1216 (qUsed 0) ++ done_ W 12 (ln t) i j 2 1220 (qUsed 1) ++ [⟨i + 1, j, 4, .wait (kFull (Q % 3)) (odd (Q / 3 + 1))⟩, ⟨i + 1, j, 5, .fence .tcAfter⟩] ++ weigh W 12 (ln t) i j 6 0 (Q % 3) G acc 1238 1239 1241 1242 true ++
       done_ W 12 (ln t) i j 24 1274 (summed 0) ++ weigh W 12 (ln t) i j 26 1 (Q % 3) G acc 1281 0 1283 1284 false ++ done_ W 12 (ln t) i j 44 1316 (summed 1) ++ done_ W 12 (ln t) i j 46 1320 (kUsed (Q % 3)) ++ F) := by
  have T := h.text t
  unfold weigh done_
  simp only [Bool.false_eq_true]
  simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, eight_eq, six_eq, two_eq]
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 16) (n := 0) rfl rfl (by decide)) (by decide) rfl ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 24) (n := 0) rfl rfl (by decide)) (by decide) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_full (Q)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kFull ((Q) % 3)) (n := 0) rfl rfl (by have := (st_ok (Q)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (Q)).1 rfl (st_odd1 (Q)) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.wait h rfl rfl (opd_adr (o := 96) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := G + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl15 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr15 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_kAtA (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc1 (kAt_lt (Q))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc2 _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc3' _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 64 + 128 * 0) rfl ?_
  refine Go.shfl h (f := fun _ => 64 + 128 * 0) rfl rfl (by decide) rfl rfl ?_
  refine Go.shfl h (f := fun _ => descV (kAt ((Q) % 3))) rfl rfl (by decide) rfl (Nat.mod_eq_of_lt (lt_trans (descKV_lt (Nat.mod_lt _ (by decide))).2 (by decide))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 256 + 128 * 0) rfl ?_
  refine Go.shfl h (f := fun _ => 256 + 128 * 0) rfl rfl (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.at hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 136381584) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := hiDesc) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack0 (Nat.mod_lt _ (by decide))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (flag_ne acc) ?_
  refine Go.sum1 h (u := 0) (i := 0) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (flag_acc _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 1) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 2) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 3) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 4) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 5) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 112) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := G + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_step (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 6) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_step (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 0) (i := 7) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.keep (b' := [(774, acc.toNat), (902, adr (8 * (Q % 3))), (915, descV (kAt (Q % 3)))] ++ qs 1 ++ keys12 k q t i G Q) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 144) (n := 0) rfl rfl (by decide)) (by decide) rfl ?_
  refine Go.wait h rfl rfl (opd_adr (o := 104) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := G + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 64 + 128 * 1) rfl ?_
  refine Go.shfl h (f := fun _ => 64 + 128 * 1) rfl rfl (by decide) rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 256 + 128 * 1) rfl ?_
  refine Go.shfl h (f := fun _ => 256 + 128 * 1) rfl rfl (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.at hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 136381584) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := hiDesc) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack0 (Nat.mod_lt _ (by decide))) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (flag_ne acc) ?_
  refine Go.sum1 h (u := 1) (i := 0) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (flag_acc _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 1) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 1) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 2) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 2) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 3) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 3) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 4) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 4) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_add (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 5) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 120) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := G + 1) (by omega)) ?_
  refine Go.fence h rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_step (i := 5) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 6) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_step (i := 6) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (dV_pack (i := 7) (Nat.mod_lt _ (by decide)) (by decide)) ?_
  refine Go.sum1 h (u := 1) (i := 7) rfl rfl rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.keep (b' := [(774, acc.toNat), (902, adr (8 * (Q % 3)))] ++ qs 1 ++ keys12 k q t i G Q) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 152) (n := 0) rfl rfl (by decide)) (by decide) rfl ?_
  refine Go.commit1 h rfl rfl rfl rfl rfl (by decide) rfl (hW.at hw) (opd_adr (o := 8 * ((Q) % 3)) (n := 56) (o' := kUsed ((Q) % 3)) rfl (by unfold kUsed; omega) (by omega)) (st_ok (Q)).2.1 rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (Q)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next6 (Q)) ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((cont _).mono (by omega))

/-- The answer, and the next tile. -/
theorem next12 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 12) {c i n G P j : Nat} {F : List Entry} (hi : i < W.T)
    (cont : i + 1 < W.T → ∀ m, Go k d q t n 816 m (regs12 k q t (i + 1) (W.block k c (i + 1)) (G + 1) P) F)
    (last : i + 1 = W.T → ∀ m, Go k d q t n 1374 m [(36, wp t), (627, 0)] F) :
    Go k d q t (n + 50) 1329 m ([(685, i % 2), (689, i % 2), (688, G % 2), (687, P % 3), (686, P / 3 % 2)] ++ qs 1 ++ held12 k q t) (answer W i j 48 ++ F) := by
  have T := h.text t
  refine Go.wait h rfl rfl (opd_adr (o := 2336) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := i + 1) (by omega)) ?_
  refine Go.answer h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (opd_adr (o := 2352) (n := 0) rfl rfl (by decide)) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.keep (b' := [(975, crd (W.resp i) 48 16), (972, crd (W.resp i) 32 16), (969, crd (W.resp i) 0 32), (965, flagOf (W.resp i)), (685, i % 2), (689, i % 2), (688, G % 2), (687, P % 3), (686, P / 3 % 2)] ++ qs 1 ++ held12 k q t) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine Go.seg h 20 [975, 972, 969, 965, 685, 689, 688, 687, 686, 634, 636, 637, 638, 639, 640, 641, 642, 623, 624, 625, 627, 643, 647, 648, 676, 680, 677, 678, 679, 681, 682, 683, 684, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 59, 68, 77, 78, 87, 119, 136] [1347, 1348, 1349, 1350, 1351, 1352, 1353, 1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364, 1365, 1366] [666] rfl (by decide +kernel) ?_
  rintro f ⟨e1347, e1348, e1349, e1350, e1351, e1352, e1353, e1354, e1355, e1356, e1357, e1358, e1359, e1360, e1361, e1362, e1363, e1364, e1365, e1366, -⟩
  obtain ⟨hl, hL⟩ := crd_block (c := c) h hW hi e1347 e1348
  have hx := tile_x h hL hl rfl rfl (.inl e1349) e1350 e1351 e1352 e1353 e1354 e1355 e1356 e1357 e1358 e1359 e1360 e1361 e1362 e1363 e1364 e1365 e1366
  rw [show ([666].map fun r => (r, f r)) = [(666, f 666)] from rfl, hx.1, flagOf_eq hW hi]
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.arrive h rfl rfl (.inr rfl) (opd_adr (o := 2344) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl rfl (by decide) fun _ => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (turn i) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (turn i) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (turn G) ?_
  rcases Nat.lt_or_ge (i + 1) W.T with hc | hc
  · rw [ind_one hc]
    exact Flow.Go.taken T rfl rfl rfl (by decide) (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((cont hc _).mono (by omega)))
  · rw [ind_zero (by omega)]
    exact Go.no h rfl rfl rfl (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((last (by omega) _).mono (by omega)))

/-- All blocks of keys but the first. -/
theorem keys_loop12 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 12) {c i n : Nat} {F : List Entry} (hr : -2 ^ 24 + 2 ≤ q.reach (W.block k c i) ∧ q.reach (W.block k c i) ≤ 2 ^ 24)
    (cont : ∀ m, Go k d q t n 1216 m ([(774, true.toNat)] ++ qs 1 ++ keys12 k q t i (W.K k q c i + W.n k q c i - 1) (2 * (W.K k q c i + W.n k q c i) - 1)) F) : ∀ (r j m m' : Nat) (acc : Bool), acc = decide (j + 1 ≠ 1) → j + 1 + (r + 1) = W.n k q c i →
    Go k d q t (n + 370 * (r + 1)) 978 m ([(774, acc.toNat), (775, wd (q.reach (W.block k c i) - 2)), (776, j), (718, 0), (742, 128)] ++ qs 1 ++ keys12 k q t i (W.K k q c i + j) (2 * (W.K k q c i + j) + 1))
      (run (fun j _ => part12 k q c W 12 (ln t) i j) (r + 1) (j + 1) m' ++ F) := by
  have one : ∀ {n j m : Nat} {acc : Bool} {F : List Entry}, acc = decide (j + 1 ≠ 1) → j + 1 < W.n k q c i → (∀ m, Go k d q t n 1215 m ([(894, ind ((j : Int) ≠ q.reach (W.block k c i) - 2)), (774, true.toNat), (775, wd (q.reach (W.block k c i) - 2)), (776, j + 1), (718, 0), (742, 128)] ++ qs 1 ++
      keys12 k q t i (W.K k q c i + (j + 1)) (2 * (W.K k q c i + (j + 1)) + 1)) F) →
      Go k d q t (n + 364) 978 m ([(774, acc.toNat), (775, wd (q.reach (W.block k c i) - 2)), (776, j), (718, 0), (742, 128)] ++ qs 1 ++ keys12 k q t i (W.K k q c i + j) (2 * (W.K k q c i + j) + 1)) (part12 k q c W 12 (ln t) i (j + 1) ++ F) := by
    intro n j m acc F ha hj cont
    have T := h.text t
    have hn : W.n k q c i = q.visits_ (W.block k c i) := rfl
    have hv : (q.visits_ (W.block k c i) : Int) = q.reach (W.block k c i) := visits_more (by unfold Call.visits_ at hn; omega)
    unfold part12
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, ← ha, show W.K k q c i + (j + 1) - 1 = W.K k q c i + j from rfl, show 2 * (W.K k q c i + (j + 1)) = 2 * (W.K k q c i + j) + 1 + 1 from rfl, show 2 * (W.K k q c i + j) + 1 + 1 - 1 = 2 * (W.K k q c i + j) + 1 from rfl]
    have b2 := fun m => more12' (m := m) (v0 := wd (q.reach (W.block k c i) - 2)) (v1 := j) (j := j + 1) (s0 := 55) (acc := acc) (Q := 2 * (W.K k q c i + j) + 1) (F := F) (n := n + 4) h hW hw fun m => by
      refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := j + 1) (by rw [a_add]; omega) ?_
      refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := ind ((j : Int) ≠ q.reach (W.block k c i) - 2)) (ne_wd (wd_nat (n := j) (by omega)).symm rfl (by unfold Fits32; omega) (by unfold Fits32; omega) rfl) ?_
      refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
      refine Flow.Go.alu T rfl rfl rfl rfl rfl rfl ?_
      exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont m)
    have b1 := more12 (m := m) (j := j + 1) (s0 := 24) (acc := acc) (Q := 2 * (W.K k q c i + j) + 1) h hW hw b2
    simp only [List.append_assoc] at b1 ⊢
    exact b1.mono (by omega)
  intro r
  induction r with
  | zero =>
    intro j m m' acc ha hj
    have hn : W.n k q c i = q.visits_ (W.block k c i) := rfl
    have hv : (q.visits_ (W.block k c i) : Int) = q.reach (W.block k c i) := visits_more (by unfold Call.visits_ at hn; omega)
    simp only [run, List.append_nil]
    refine Flow.Go.mono (n := n + 1 + 364) ?_ (by omega)
    refine one ha (by omega) fun m => ?_
    rw [ind_zero (by omega)]
    have e1 : W.K k q c i + (j + 1) = W.K k q c i + W.n k q c i - 1 := by omega
    have e2 : 2 * (W.K k q c i + (j + 1)) + 1 = 2 * (W.K k q c i + W.n k q c i) - 1 := by omega
    rw [e2, e1]
    exact Go.no h rfl rfl rfl (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont m))
  | succ r ih =>
    intro j m m' acc ha hj
    have hn : W.n k q c i = q.visits_ (W.block k c i) := rfl
    have hv : (q.visits_ (W.block k c i) : Int) = q.reach (W.block k c i) := visits_more (by unfold Call.visits_ at hn; omega)
    rw [run, show ∀ a b c : List Entry, a ++ b ++ c = a ++ (b ++ c) from fun _ _ _ => List.append_assoc ..]
    have hB : 370 * (r + 1 + 1) = 370 * (r + 1) + 370 := by omega
    rw [hB]
    generalize 370 * (r + 1) = B at ih ⊢
    have next := fun m => ih (j + 1) m (m' + mets (part12 k q c W 12 (ln t) i (j + 1))) true (by simp) (by omega)
    generalize run (fun j _ => part12 k q c W 12 (ln t) i j) (r + 1) (j + 1 + 1) _ ++ F = X at next ⊢
    refine Flow.Go.mono (n := n + B + 1 + 364) ?_ (by omega)
    refine one (n := n + B + 1) (j := j) (acc := acc) ha (by omega) fun m => ?_
    rw [ind_one (by omega)]
    exact Flow.Go.taken (h.text t) rfl rfl rfl (by decide) (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (next m))

/-- One tile. -/
theorem tile12 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 12) {c i n m' : Nat} {F : List Entry} (hi : i < W.T) (hL : W.block k c i < q.nblocks)
    (cont : i + 1 < W.T → ∀ m, Go k d q t n 816 m (regs12 k q t (i + 1) (W.block k c (i + 1)) (W.K k q c (i + 1)) (2 * W.K k q c (i + 1))) F)
    (last : i + 1 = W.T → ∀ m, Go k d q t n 1374 m [(36, wp t), (627, 0)] F) :
    Go k d q t (n + 500 + 370 * ((q.keys + 127) / 128 + 1)) 816 m (regs12 k q t i (W.block k c i) (W.K k q c i) (2 * W.K k q c i)) (step12 k q c W 12 (ln t) i m' ++ F) := by
  have hle := World.n_le (k := k) (q := q) (c := c) (W := W) i
  have hpos := World.n_pos (k := k) (q := q) (c := c) (W := W) i
  have T := h.text t
  have hr := reach_fits (L := W.block k c i) h
  have hn : W.n k q c i = q.visits_ (W.block k c i) := rfl
  have hK : W.K k q c (i + 1) = W.K k q c i + W.n k q c i := rfl
  have e1 : W.K k q c i + W.n k q c i - 1 + 1 = W.K k q c (i + 1) := by omega
  have e2 : 2 * (W.K k q c i + W.n k q c i) - 1 + 1 = 2 * W.K k q c (i + 1) := by omega
  have ask := fun m => next12 (m := m) (j := W.n k q c i) (F := F) (n := n) (G := W.K k q c i + W.n k q c i - 1) (P := 2 * (W.K k q c i + W.n k q c i) - 1 + 1) (c := c) (t := t) h hW hw hi (by rw [e1, e2]; exact cont) last
  have fin := fun m => last12 (m := m) (j := W.n k q c i) (acc := decide (W.n k q c i ≠ 1)) h hW hw ask
  unfold step12
  simp only [List.append_assoc] at fin ⊢
  obtain ⟨r, hr'⟩ : ∃ r, W.n k q c i = r + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
  generalize hG : done_ W 12 (ln t) i (W.n k q c i) 0 1216 (qUsed 0) ++ _ = X at fin ⊢
  clear hG
  rw [show run (fun j _ => part12 k q c W 12 (ln t) i j) (W.n k q c i) 0 m' = part12 k q c W 12 (ln t) i 0 ++ run (fun j _ => part12 k q c W 12 (ln t) i j) r 1 (m' + mets (part12 k q c W 12 (ln t) i 0)) by rw [hr']; rfl, List.append_assoc]
  refine Flow.Go.mono (n := n + 250 + 370 * r + 10 + 200) ?_ (by omega)
  refine first12 h hW hw rfl hL fun m => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := ind (q.reach (W.block k c i) < 2)) (lt_wd (b := 2) rfl rfl (by unfold Fits32; omega) (by decide) rfl) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  by_cases one : q.reach (W.block k c i) < 2
  · have hv := visits_one one
    obtain rfl : r = 0 := by omega
    rw [ind_one one, run, List.nil_append]
    have f0 := fin
    rw [show decide (W.n k q c i ≠ 1) = false by simp; omega, show W.K k q c i + W.n k q c i - 1 = W.K k q c i by omega, show 2 * (W.K k q c i + W.n k q c i) - 1 = 2 * W.K k q c i + 1 by omega] at f0
    exact Flow.Go.taken T rfl rfl rfl (by decide) (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((f0 _).mono (by omega)))
  · have hv := visits_more one
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [ind_zero one]
    refine Go.no h rfl rfl rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dec2_wd rfl rfl) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := false.toNat) rfl ?_
    rw [show decide (W.n k q c i ≠ 1) = true by simp; omega] at fin
    exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((keys_loop12 h hW hw hr fin r 0 _ _ false rfl (by omega)).mono (by omega))

theorem out12 (h : Setup k d q) (hw : wp t = 12) : Go k d q t 20 1374 m [(36, wp t), (627, 0)] (fin12 W) := by
  refine Go.relinq h rfl rfl ?_
  refine Go.bar h (i := 2) rfl rfl rfl (.inr (.inr rfl)) (.inl ⟨rfl, rfl⟩) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 512) rfl ?_
  refine Go.dealloc h rfl rfl rfl rfl ?_
  exact (Go.leave_ (n := 0) h rfl (by omega)).mono (by omega)

theorem loop12 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 12) : ∀ (r i m m' : Nat), i + (r + 1) = W.T →
    Go k d q t (20 + (r + 1) * (500 + 370 * ((q.keys + 127) / 128 + 1))) 816 m (regs12 k q t i (W.block k t.1 i) (W.K k q t.1 i) (2 * W.K k q t.1 i)) (run (step12 k q t.1 W 12 (ln t)) (r + 1) i m' ++ fin12 W) := by
  intro r
  induction r with
  | zero =>
    intro i m m' hi
    rw [run, run, List.append_nil]
    exact (tile12 (n := 20) h hW hw (by omega) (hW.block (h.cta t) (by omega)) (fun hc => absurd hc (by omega)) fun hc m => out12 h hw).mono (by omega)
  | succ r ih =>
    intro i m m' hi
    rw [run, List.append_assoc]
    exact (tile12 (n := 20 + (r + 1) * (500 + 370 * ((q.keys + 127) / 128 + 1))) h hW hw (by omega) (hW.block (h.cta t) (by omega)) (fun hc m => ih (i + 1) m _ (by omega)) fun hc => absurd hc (by omega)).mono
      (by rw [Nat.succ_mul (r + 1)]; omega)

set_option maxHeartbeats 1000000 in
theorem walk12 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 12) :
    Go k d q t (enough q) 742 m (base k q t) (start12 ++ (run (step12 k q t.1 W 12 (ln t)) W.T 0 (m + mets start12) ++ fin12 W)) := by
  have T := h.text t
  have hT := hW.few
  have hL := h.cta t
  obtain ⟨r, hr⟩ : ∃ r, W.T = r + 1 := ⟨W.T - 1, by have := hW.pos; omega⟩
  generalize m + mets start12 = m'
  refine Flow.Go.mono (n := 20 + (r + 1) * (500 + 370 * ((q.keys + 127) / 128 + 1)) + 80) ?_ ?_
  · unfold start12
    simp only [List.cons_append, List.nil_append]
    refine Go.par h (i := 26) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
    rw [arg_full h]
    refine Go.par h (i := 15) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
    rw [arg_heads h]
    refine Go.par h (i := 14) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
    rw [arg_blocks h]
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 512) rfl ?_
    refine Go.alloc h rfl rfl (opd_adr (o := 0) (n := 280) (o' := handleAt) rfl rfl (by decide)) rfl ?_
    refine Go.bar h (i := 2) rfl rfl rfl (.inr (.inr rfl)) (.inl ⟨rfl, rfl⟩) ?_
    refine Go.handle h rfl rfl (opd_adr (o := 0) (n := 280) (o' := handleAt) rfl rfl (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr (qAt 1)) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc1 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc2 _) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (desc3 _) ?_
    refine Go.shfl h (f := fun _ => descK (qAt 1)) rfl rfl (by decide) rfl (Nat.mod_eq_of_lt (by rw [descQ_eq.2]; decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := dQ 1 0) (dQ_first0) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_first (i := 1) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 1) (by decide) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_first (i := 2) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 2) (by decide) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_first (i := 3) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 3) (by decide) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_first (i := 4) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 4) (by decide) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_first (i := 5) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 5) (by decide) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_first (i := 6) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 6) (by decide) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_first (i := 7) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dQ_pack (u := 1) (i := 7) (by decide) (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 136316048) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 136381584) rfl ?_
    refine Go.keep (b' := [(642, dQ 1 7), (641, dQ 1 6), (640, dQ 1 5), (639, dQ 1 4), (638, dQ 1 3), (637, dQ 1 2), (636, dQ 1 1), (634, dQ 1 0), (643, 136316048), (627, 0), (625, q.blocks), (624, q.heads), (623, q.pairs / q.group)] ++ base k q t) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
    refine Go.seg h 32 [642, 641, 640, 639, 638, 637, 636, 634, 643, 627, 625, 624, 623, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802] [647, 648, 666, 676] rfl (by decide +kernel) ?_
    rintro f ⟨e771, e772, e773, e774, e775, e776, e777, e778, e779, e780, e781, e782, e783, e784, e785, e786, e787, e788, e789, e790, e791, e792, e793, e794, e795, e796, e797, e798, e799, e800, e801, e802, -⟩
    have hx := tile_x h hL (blockNo h hL e771 e772) (cvt_field e773) (cvt_field e774) (.inr e775) e776 e777 e778 e779 e780 e781 e782 e783 e784 e785 e786 e787 e788 e789 e790 e791 e792
    rw [show ([647, 648, 666, 676].map fun r => (r, f r)) = [(647, f 647), (648, f 648), (666, f 666), (676, f 676)] from rfl, hx.1, cvt_field e773, cvt_field e774, ceil128 (keys_wd h).1 (keys_wd h).2 e793 e794 e795 e796 e797 e798 e799 e800 e801 e802]
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 8) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 104) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 120) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := AluOp.apply (.sub 32) [q.keys, q.queries]) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 88) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 152) (adr_add32 (by decide)) ?_
    refine Go.mapa h rfl rfl rfl (by rw [adr_eq]; decide) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 24) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    rw [hr]
    have go := loop12 h hW hw r 0 (m + 1 + 1 + 1) m' (by omega)
    rw [show W.K k q t.1 0 = 0 from rfl] at go
    exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (go.mono (by omega))
  · unfold enough
    have : (r + 1) * (500 + 370 * ((q.keys + 127) / 128 + 1)) ≤ (q.nblocks + 1) * (500 * ((q.keys + 127) / 128 + 3)) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 3 ≤ (q.nblocks + 1) * ((q.keys + 127) / 128 + 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_left_comm] at this
    omega
end Lachesis.FA4Causal
