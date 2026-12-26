import Kernels.FA4Causal.Lead

/-! # Warp 14 has the inputs copied and asks for the next tile

A script wrote the steps. Lines 398-556 begin a tile (`first14`), 561-645 are one more block of keys (`more14`), 646-710 the request and its answer (`ask14`), 711-741 the end (`last14`).
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World} {m : Nat}

def held14 (k : KLaunch) (q : Call) (t : Thread k) : Regs :=
  [(260, q.pairs / q.group), (261, q.group), (262, q.heads), (263, q.blocks), (266, (k.arg 22).field 8 1), (267, (k.arg 22).field 9 1), (290, (k.arg 18).field 8 1), (291, (k.arg 18).field 9 1),
   (308, wd (((q.keys : Int) + 127) / 128)), (314, AluOp.apply (.sub 32) [q.keys, q.queries]), (309, adr 84992), (310, adr 8), (311, adr 24), (312, adr 101376), (313, adr 117760), (315, adr 2336), (316, adr 2344), (317, adr 68608),
   (9, 1572864), (10, 1835008), (11, 2097152), (15, (k.arg 18).field 4 4), (16, q.heads),
   (17, (k.arg 20).field 8 1), (18, (k.arg 20).field 9 1), (19, (k.arg 20).field 4 4), (20, q.group), (23, (k.arg 22).field 4 4), (24, q.group * q.blocks),
   (25, (k.arg 24).field 8 1), (26, (k.arg 24).field 9 1), (27, (k.arg 24).field 4 4), (28, max (q.pairs % q.group) 1), (30, adr 0), (36, wp t), (59, adr 16), (119, adr 2336), (129, adr 2344), (134, ln t), (136, adr 2352)]
/-- In the block's tile `i`, after `P` copies of keys and values. -/
def count14 (i P : Nat) : Regs := [(318, i % 2), (319, (i + 1) % 2), (320, (P / 3 + 1) % 2), (321, P % 3)]
def regs14 (k : KLaunch) (q : Call) (t : Thread k) (i L P : Nat) : Regs := [(286, q.tileX L), (296, q.tileB L), (298, q.tileH L), (322, (i + 1) % 2)] ++ count14 i P ++ held14 k q t
/-- The same in a tile, its first blocks brought. -/
def keys14 (k : KLaunch) (q : Call) (t : Thread k) (i L P : Nat) : Regs := [(339, wd (q.reach L)), (340, wd (q.reach L - 1)), (296, q.tileB L), (298, q.tileH L), (322, (i + 1 + 1) % 2)] ++ count14 i P ++ held14 k q t

theorem row_toInt (h : Setup k d q) (L : Nat) : toInt 32 (q.row0 L) = (q.row0 L : Int) := toInt_small (by have := row0_lt (L := L) h; have := h.host.words.1; omega)
theorem row_toInt' (h : Setup k d q) (L : Nat) : toInt 32 (q.row0 L + 128) = (q.row0 L : Int) + 128 := by
  rw [toInt_small (by have := row0_lt (L := L) h; have := h.host.words.1; omega)]; push_cast; rfl

set_option maxHeartbeats 1000000 in
theorem first14 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 14) {c i n P : Nat} {F : List Entry} (hP : P = 2 * W.K k q c i) (hL : W.block k c i < q.nblocks)
    (cont : ∀ m, Go k d q t n 557 m (keys14 k q t i (W.block k c i) (P + 1 + 1)) F) :
    Go k d q t (n + 200) 398 m (regs14 k q t i (W.block k c i) P) (part14 k q c W 14 (ln t) i 0 ++ F) := by
  have T := h.text t
  unfold part14 bring bringQ
  simp only [↓reduceIte, Nat.add_zero, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append]
  rw [← hP]
  generalize W.block k c i = L at *
  have hb := And.intro (tileH_lt (L := L) h) (tileB_lt h hL)
  have hv : 0 < q.visits_ L := by unfold Call.visits_; omega
  refine Go.seg h 18 [286, 296, 298, 322, 318, 319, 320, 321, 260, 261, 262, 263, 266, 267, 290, 291, 308, 314, 309, 310, 311, 312, 313, 315, 316, 317, 9, 10, 11, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 30, 36, 59, 119, 129, 134, 136] [398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415] [325, 339, 340] rfl (by decide +kernel) ?_
  rintro f ⟨e398, e399, e400, e401, e402, e403, e404, e405, e406, e407, e408, e409, e410, e411, e412, e413, e414, e415, -⟩
  have hr := reach_wd h rfl (ceil128 (span_wd h hL rfl rfl e401 e402 e403) (span_fits h).1 e404 e405 e406 e407 e408 e409 e410 e411 e412 e413) e414
  rw [show ([325, 339, 340].map fun r => (r, f r)) = [(325, f 325), (339, f 339), (340, f 340)] from rfl, row0_ h hL rfl e398 e399 e400, dec_wd hr e415, hr]
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_full (P)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kFull ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P)).1 rfl (st_odd (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_used (P)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kUsed ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).2.1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P)).2.1 rfl (st_odd (P)) ?_
  refine Go.tell h rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) (hW.at hw) (opd_adr (o := kFull ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).1.1; have : smBytes = 232448 := rfl; omega)) (st_ok (P)).1 rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl15 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr15 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl key0_first ?_
  refine Go.bring1 h (y := .k) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (st_kAt (P) rfl) (opd_adr (o := kFull ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl rfl (key0_toInt h hv) (.inl rfl) hb (st_ok (P)).2.2.1 (st_ok (P)).1 rfl rfl ?_
  refine Go.bring1 h (y := .k) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (st_kAt' (P) rfl) (opd_adr (o := kFull ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl rfl (key0_toInt h hv) (.inr rfl) hb (st_ok (P)).2.2.2 (st_ok (P)).1 rfl rfl ?_
  refine Go.wait h rfl rfl (opd_adr (o := 0) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd rfl) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 16) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd rfl) ?_
  refine Go.tell h rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) (hW.at hw) (opd_adr (o := 0) (n := 0) rfl rfl (by decide)) (by decide) rfl (by decide) ?_
  refine Go.bring1 h (y := .q) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (opd_adr (o := 68608) (n := 0) rfl rfl (by decide)) (opd_adr (o := 0) (n := 0) rfl rfl (by decide)) rfl rfl rfl (row_toInt h L) (.inl rfl) hb (by decide) (by decide) rfl rfl ?_
  refine Go.bring1 h (y := .q) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (opd_adr (o := 84992) (n := 0) rfl rfl (by decide)) (opd_adr (o := 0) (n := 0) rfl rfl (by decide)) rfl rfl rfl (row_toInt h L) (.inr rfl) hb (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next5 (P)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 8) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd rfl) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 24) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd rfl) ?_
  refine Go.tell h rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) (hW.at hw) (opd_adr (o := 8) (n := 0) rfl rfl (by decide)) (by decide) rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (row0_add h) ?_
  refine Go.bring1 h (y := .q) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (opd_adr (o := 101376) (n := 0) rfl rfl (by decide)) (opd_adr (o := 8) (n := 0) rfl rfl (by decide)) rfl rfl rfl (row_toInt' h L) (.inl rfl) hb (by decide) (by decide) rfl rfl ?_
  refine Go.bring1 h (y := .q) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (opd_adr (o := 117760) (n := 0) rfl rfl (by decide)) (opd_adr (o := 8) (n := 0) rfl rfl (by decide)) rfl rfl rfl (row_toInt' h L) (.inr rfl) hb (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (turn (i + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_full (P + 1)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kFull ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P + 1)).1 rfl (st_odd (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_used (P + 1)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kUsed ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).2.1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P + 1)).2.1 rfl (st_odd (P + 1)) ?_
  refine Go.tell h rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) (hW.at hw) (opd_adr (o := kFull ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).1.1; have : smBytes = 232448 := rfl; omega)) (st_ok (P + 1)).1 rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl15 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr15 (P + 1)) ?_
  refine Go.bring1 h (y := .v) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (st_kAt (P + 1) rfl) (opd_adr (o := kFull ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl rfl (key0_toInt h hv) (.inl rfl) hb (st_ok (P + 1)).2.2.1 (st_ok (P + 1)).1 rfl rfl ?_
  refine Go.bring1 h (y := .v) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (st_kAt' (P + 1) rfl) (opd_adr (o := kFull ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl rfl (key0_toInt h hv) (.inr rfl) hb (st_ok (P + 1)).2.2.2 (st_ok (P + 1)).1 rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next5 (P + 1)) ?_

  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((cont _).mono (by omega))

set_option maxHeartbeats 1000000 in
theorem more14 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 14) {c i j n P : Nat} {F : List Entry} (hP : P = 2 * (W.K k q c i + (j + 1))) (hL : W.block k c i < q.nblocks) (hj : j + 1 < W.n k q c i)
    (cont : ∀ m, Go k d q t n 645 m ([(538, ind ((j : Int) + 1 ≠ q.reach (W.block k c i) - 1)), (464, wd (q.reach (W.block k c i) - 2)), (465, j + 1)] ++ keys14 k q t i (W.block k c i) (P + 1 + 1)) F) :
    Go k d q t (n + 100) 561 m ([(464, wd (q.reach (W.block k c i) - 2)), (465, j)] ++ keys14 k q t i (W.block k c i) P) (part14 k q c W 14 (ln t) i (j + 1) ++ F) := by
  have T := h.text t
  unfold part14 bring
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append]
  rw [← hP]
  unfold World.n at hj
  generalize W.block k c i = L at *
  have hb := And.intro (tileH_lt (L := L) h) (tileB_lt h hL)
  have hr := reach_fits (L := L) h
  have hv : (q.visits_ L : Int) = q.reach L := visits_more (by unfold Call.visits_ at hj; omega)
  have hjw : j = wd j := (wd_nat (by omega)).symm
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_full (P)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kFull ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P)).1 rfl (st_odd (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_used (P)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kUsed ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).2.1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P)).2.1 rfl (st_odd (P)) ?_
  refine Go.tell h rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) (hW.at hw) (opd_adr (o := kFull ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).1.1; have : smBytes = 232448 := rfl; omega)) (st_ok (P)).1 rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl15 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr15 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (sub_wd rfl hjw rfl) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (key0_next j) ?_
  refine Go.bring1 h (y := .k) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (st_kAt (P) rfl) (opd_adr (o := kFull ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl rfl (key0_toInt h hj) (.inl rfl) hb (st_ok (P)).2.2.1 (st_ok (P)).1 rfl rfl ?_
  refine Go.bring1 h (y := .k) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (st_kAt' (P) rfl) (opd_adr (o := kFull ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl rfl (key0_toInt h hj) (.inr rfl) hb (st_ok (P)).2.2.2 (st_ok (P)).1 rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next5 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_full (P + 1)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kFull ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P + 1)).1 rfl (st_odd (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_used (P + 1)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kUsed ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).2.1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P + 1)).2.1 rfl (st_odd (P + 1)) ?_
  refine Go.tell h rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) (hW.at hw) (opd_adr (o := kFull ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).1.1; have : smBytes = 232448 := rfl; omega)) (st_ok (P + 1)).1 rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl15 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr15 (P + 1)) ?_
  refine Go.bring1 h (y := .v) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (st_kAt (P + 1) rfl) (opd_adr (o := kFull ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl rfl (key0_toInt h hj) (.inl rfl) hb (st_ok (P + 1)).2.2.1 (st_ok (P + 1)).1 rfl rfl ?_
  refine Go.bring1 h (y := .v) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) rfl (hW.at hw) rfl (st_kAt' (P + 1) rfl) (opd_adr (o := kFull ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl rfl (key0_toInt h hj) (.inr rfl) hb (st_ok (P + 1)).2.2.2 (st_ok (P + 1)).1 rfl rfl ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next5 (P + 1)) ?_
  have hnext : AluOp.apply (.add 32) [j, 1] = j + 1 := by rw [a_add]; omega
  refine Flow.Go.alu T rfl rfl rfl rfl rfl hnext ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := ind ((j : Int) + 1 ≠ q.reach L - 1)) (by rw [show j + 1 = wd ((j : Int) + 1) from (wd_nat (n := j + 1) (by omega)).symm, wd_ne (by unfold Fits32; omega) (by unfold Fits32; omega)]) ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((cont _).mono (by omega))

/-- All blocks of keys but the first. -/
theorem keys_loop14 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 14) {c i n : Nat} {F : List Entry} (hL : W.block k c i < q.nblocks)
    (cont : ∀ m, Go k d q t n 646 m (keys14 k q t i (W.block k c i) (2 * W.K k q c (i + 1))) F) : ∀ (r j m m' : Nat), j + 1 + (r + 1) = W.n k q c i →
    Go k d q t (n + 101 * (r + 1)) 561 m ([(464, wd (q.reach (W.block k c i) - 2)), (465, j)] ++ keys14 k q t i (W.block k c i) (2 * (W.K k q c i + (j + 1))))
      (run (fun j _ => part14 k q c W 14 (ln t) i j) (r + 1) (j + 1) m' ++ F) := by
  intro r
  induction r with
  | zero =>
    intro j m m' hj
    have hv : (q.visits_ (W.block k c i) : Int) = q.reach (W.block k c i) := visits_more (by have : W.n k q c i = q.visits_ (W.block k c i) := rfl; unfold Call.visits_ at this; omega)
    have hn : W.n k q c i = q.visits_ (W.block k c i) := rfl
    have hK : 2 * (W.K k q c i + (j + 1)) + 1 + 1 = 2 * W.K k q c (i + 1) := by change _ = 2 * (W.K k q c i + W.n k q c i); omega
    simp only [run, List.append_nil]
    refine Flow.Go.mono (n := n + 1 + 100) ?_ (by omega)
    refine more14 h hW hw rfl hL (by omega) fun m => ?_
    rw [hK, ind_zero (by omega)]
    exact Go.no h rfl rfl rfl (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont m))
  | succ r ih =>
    intro j m m' hj
    have hv : (q.visits_ (W.block k c i) : Int) = q.reach (W.block k c i) := visits_more (by have : W.n k q c i = q.visits_ (W.block k c i) := rfl; unfold Call.visits_ at this; omega)
    have hn : W.n k q c i = q.visits_ (W.block k c i) := rfl
    have hK : 2 * (W.K k q c i + (j + 1)) + 1 + 1 = 2 * (W.K k q c i + (j + 1 + 1)) := by omega
    rw [run, List.append_assoc]
    refine Flow.Go.mono (n := n + 101 * (r + 1) + 1 + 100) ?_ (by omega)
    refine more14 h hW hw rfl hL (by omega) fun m => ?_
    rw [hK, ind_one (by omega)]
    exact Flow.Go.taken (h.text t) rfl rfl rfl (by decide) (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (ih (j + 1) m _ (by omega)))

/-- The request and its answer. -/
theorem ask14 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 14) {c i n P j : Nat} {F : List Entry} (hi : i < W.T)
    (cont : i + 1 < W.T → ∀ m, Go k d q t n 398 m (regs14 k q t (i + 1) (W.block k c (i + 1)) P) F)
    (last : i + 1 = W.T → ∀ m, Go k d q t n 711 m ([(322, (i + 1 + 1) % 2)] ++ count14 (i + 1) P ++ held14 k q t) F) :
    Go k d q t (n + 100) 646 m (keys14 k q t i (W.block k c i) P)
      (⟨i + 1, j, 0, .wait noted (odd i)⟩ :: (only (ln t = 0) [⟨i + 1, j, 1, .arrive answered 16⟩] ++ (⟨i + 1, j, 2, .elect 652⟩ :: (only (ln t = W.lead 14) [⟨i + 1, j, 3, .ask⟩] ++ (answer W i j 4 ++ F))))) := by
  have T := h.text t
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := ind (ln t ≠ 0)) (by rw [a_ne]; congr 1; exact propext (by omega)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 2344) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd rfl) ?_
  have rest : ∀ m n', n' = n + 80 → Go k d q t n' 652 m (keys14 k q t i (W.block k c i) P) (⟨i + 1, j, 2, .elect 652⟩ :: (only (ln t = W.lead 14) [⟨i + 1, j, 3, .ask⟩] ++ (answer W i j 4 ++ F))) := fun m n' hn' => by
    subst hn'
    have after : ∀ m, Go k d q t (n + 70) 656 m (keys14 k q t i (W.block k c i) P) (answer W i j 4 ++ F) := fun m => by
      refine Flow.Go.alu T rfl rfl rfl rfl rfl (turn (i + 1)) ?_
      refine Go.wait h rfl rfl (opd_adr (o := 2336) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd (m := i + 1) (by omega)) ?_
      refine Go.answer h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (opd_adr (o := 2352) (n := 0) rfl rfl (by decide)) ?_
      refine Go.fence h rfl rfl ?_
      refine Go.keep (b' := [(561, crd (W.resp i) 48 16), (558, crd (W.resp i) 32 16), (555, crd (W.resp i) 0 32), (551, flagOf (W.resp i)), (318, i % 2), (319, (i + 1 + 1) % 2), (320, (P / 3 + 1) % 2), (321, P % 3), (322, (i + 1 + 1) % 2)] ++ held14 k q t) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
      refine Go.seg h 31 [561, 558, 555, 551, 318, 319, 320, 321, 322, 260, 261, 262, 263, 266, 267, 290, 291, 308, 314, 309, 310, 311, 312, 313, 315, 316, 317, 9, 10, 11, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 30, 36, 59, 119, 129, 134, 136] [675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705] [286, 296, 298] rfl (by decide +kernel) ?_
      rintro f ⟨e675, e676, e677, e678, e679, e680, e681, e682, e683, e684, e685, e686, e687, e688, e689, e690, e691, e692, e693, e694, e695, e696, e697, e698, e699, e700, e701, e702, e703, e704, e705, -⟩
      obtain ⟨hl, hL⟩ := crd_block (c := c) h hW hi e675 e676
      have hx := tile_x h hL hl rfl rfl (.inl e677) e678 e679 e680 e681 e682 e683 e684 e686 e687 e688 e689 e690 e691 e692 e693 e694 e695
      obtain ⟨hb, hh⟩ := tile_hb h hL hx rfl rfl e685 e696 e697 e698 e699 e700 e701 e702 e703 e704 e705
      rw [show ([286, 296, 298].map fun r => (r, f r)) = [(286, f 286), (296, f 296), (298, f 298)] from rfl, hx.1, hb, hh, flagOf_eq hW hi]
      refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
      refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
      refine Go.arrive h rfl rfl (.inr rfl) (opd_adr (o := 2344) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl rfl (by decide) fun _ => ?_
      refine Flow.Go.alu T rfl rfl rfl rfl rfl (turn i) ?_
      rcases Nat.lt_or_ge (i + 1) W.T with hc | hc
      · rw [ind_one hc]
        exact Flow.Go.taken T rfl rfl rfl (by decide) (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((cont hc _).mono (by omega)))
      · rw [ind_zero (by omega)]
        exact Go.no h rfl rfl rfl (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((last (by omega) _).mono (by omega)))
    refine Go.lead h (n := n + 77) (G := [⟨i + 1, j, 3, .ask⟩]) rfl rfl rfl rfl (by decide) rfl (hW.at hw) (fun _ => ?_) ((after _).mono (by omega))
    exact Go.ask h rfl rfl (opd_adr (o := 2352) (n := 0) rfl rfl (by decide)) (opd_adr (o := 2336) (n := 0) rfl rfl (by decide)) ((after _).mono (by omega))
  by_cases e : ln t = 0
  · rw [show only (ln t = 0) [(⟨i + 1, j, 1, .arrive answered 16⟩ : Entry)] = [⟨i + 1, j, 1, .arrive answered 16⟩] from ite_eq_left e, ind_zero (by simpa using e)]
    refine Go.no h rfl rfl rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 16) rfl ?_
    refine Go.arrive h rfl rfl (.inr rfl) (opd_adr (o := 2336) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl rfl (by decide) fun _ => ?_
    exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((rest _ _ rfl).mono (by omega))
  · rw [show only (ln t = 0) [(⟨i + 1, j, 1, .arrive answered 16⟩ : Entry)] = [] from ite_eq_right e, ind_one (by simpa using e)]
    exact Flow.Go.taken T rfl rfl rfl (by decide) (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((rest _ _ rfl).mono (by omega)))

theorem last14 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 14) {c P : Nat} (hP : P = 2 * W.K k q c W.T) :
    Go k d q t 60 711 m ([(322, (W.T + 1) % 2)] ++ count14 W.T P ++ held14 k q t) (fin14 k q c W 14 (ln t)) := by
  have T := h.text t
  unfold fin14
  simp only [← hP, List.cons_append, List.nil_append]
  refine Go.wait h rfl rfl (opd_adr (o := 2344) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd rfl) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_used (P)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kUsed ((P) % 3)) (n := 0) rfl rfl (by have := (st_ok (P)).2.1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P)).2.1 rfl (st_odd (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next5 (P)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_used (P + 1)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kUsed ((P + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1)).2.1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P + 1)).2.1 rfl (st_odd (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next1 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next2 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next3 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next4 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_next5 (P + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_shl (P + 1 + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_adr (P + 1 + 1)) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (st_used (P + 1 + 1)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := kUsed ((P + 1 + 1) % 3)) (n := 0) rfl rfl (by have := (st_ok (P + 1 + 1)).2.1.1; have : smBytes = 232448 := rfl; omega)) rfl rfl (st_ok (P + 1 + 1)).2.1 rfl (st_odd (P + 1 + 1)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 8) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd rfl) ?_
  refine Go.wait h rfl rfl (opd_adr (o := 24) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl (par_odd rfl) ?_
  have out : ∀ m, Go k d q t 8 1378 m [(36, wp t), (310, adr 8)] [] := fun m => (Go.leave_ (n := 0) h rfl (by omega)).mono (by omega)
  refine Go.keep (b' := [(36, wp t), (310, adr 8)]) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  rw [← List.append_nil (only _ _)]
  refine Flow.Go.mono (n := 12 + 3) ?_ (by omega)
  refine Go.lead h (n := 12) rfl rfl rfl rfl (by decide) rfl (hW.at hw) (fun _ => ?_) ((out _).mono (by omega))
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 32768) rfl ?_
  refine Go.arrive h rfl rfl (.inl rfl) (opd_adr (o := 8) (n := 0) rfl rfl (by decide)) rfl rfl (by decide) rfl rfl (by decide) fun _ => ?_
  exact Flow.Go.jump T rfl rfl (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((out _).mono (by omega)))

/-- One tile. -/
theorem tile14 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 14) {c i n m' : Nat} {F : List Entry} (hi : i < W.T) (hL : W.block k c i < q.nblocks)
    (cont : i + 1 < W.T → ∀ m, Go k d q t n 398 m (regs14 k q t (i + 1) (W.block k c (i + 1)) (2 * W.K k q c (i + 1))) F)
    (last : i + 1 = W.T → ∀ m, Go k d q t n 711 m ([(322, (i + 1 + 1) % 2)] ++ count14 (i + 1) (2 * W.K k q c (i + 1)) ++ held14 k q t) F) :
    Go k d q t (n + 400 + 101 * ((q.keys + 127) / 128 + 1)) 398 m (regs14 k q t i (W.block k c i) (2 * W.K k q c i)) (step14 k q c W 14 (ln t) i m' ++ F) := by
  have hle := World.n_le (k := k) (q := q) (c := c) (W := W) i
  have hpos := World.n_pos (k := k) (q := q) (c := c) (W := W) i
  have T := h.text t
  have hr := reach_fits (L := W.block k c i) h
  have hn : W.n k q c i = q.visits_ (W.block k c i) := rfl
  have hK : 2 * W.K k q c (i + 1) = 2 * (W.K k q c i + W.n k q c i) := rfl
  unfold step14
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have ask := fun m => ask14 (m := m) (j := W.n k q c i) (F := F) (P := 2 * W.K k q c (i + 1)) (c := c) (t := t) h hW hw hi cont last
  obtain ⟨r, hr'⟩ : ∃ r, W.n k q c i = r + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
  generalize hG : (⟨i + 1, W.n k q c i, 0, .wait noted (odd i)⟩ :: _ : List Entry) = G at ask ⊢
  rw [hr', run, List.append_assoc]
  refine Flow.Go.mono (n := n + 100 + 101 * r + 10 + 200) ?_ (by omega)
  refine first14 h hW hw rfl hL fun m => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := ind (q.reach (W.block k c i) < 2)) (lt_wd (b := 2) rfl rfl (by unfold Fits32; omega) (by decide) rfl) ?_
  by_cases one : q.reach (W.block k c i) < 2
  · have := visits_one one
    obtain rfl : r = 0 := by omega
    rw [ind_one one, run, List.nil_append]
    rw [hr', Nat.mul_add] at hK
    rw [← hK]
    exact Flow.Go.taken T rfl rfl rfl (by decide) (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((ask _).mono (by omega)))
  · have := visits_more one
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [ind_zero one]
    refine Go.no h rfl rfl rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (dec2_wd rfl rfl) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ((keys_loop14 h hW hw hL ask r 0 _ _ (by omega)).mono (by omega))

theorem loop14 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 14) : ∀ (r i m m' : Nat), i + (r + 1) = W.T →
    Go k d q t (60 + (r + 1) * (400 + 101 * ((q.keys + 127) / 128 + 1))) 398 m (regs14 k q t i (W.block k t.1 i) (2 * W.K k q t.1 i)) (run (step14 k q t.1 W 14 (ln t)) (r + 1) i m' ++ fin14 k q t.1 W 14 (ln t)) := by
  intro r
  induction r with
  | zero =>
    intro i m m' hi
    rw [run, run, List.append_nil]
    refine (tile14 (n := 60) h hW hw (by omega) (hW.block (h.cta t) (by omega)) (fun hc => absurd hc (by omega)) fun hc m => ?_).mono (by omega)
    rw [show i + 1 = W.T from hc]
    exact last14 h hW hw rfl
  | succ r ih =>
    intro i m m' hi
    rw [run, List.append_assoc]
    exact (tile14 (n := 60 + (r + 1) * (400 + 101 * ((q.keys + 127) / 128 + 1))) h hW hw (by omega) (hW.block (h.cta t) (by omega)) (fun hc m => ih (i + 1) m _ (by omega)) fun hc => absurd hc (by omega)).mono
      (by rw [Nat.succ_mul (r + 1)]; omega)

theorem walk14 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t = 14) :
    Go k d q t (enough q) 318 m (base k q t) (run (step14 k q t.1 W 14 (ln t)) W.T 0 m ++ fin14 k q t.1 W 14 (ln t)) := by
  have T := h.text t
  have hT := hW.few
  have hL := h.cta t
  obtain ⟨r, hr⟩ : ∃ r, W.T = r + 1 := ⟨W.T - 1, by have := hW.pos; omega⟩
  refine Flow.Go.mono (n := 60 + (r + 1) * (400 + 101 * ((q.keys + 127) / 128 + 1)) + 70) ?_ ?_
  · refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) (by rw [hw]; rfl) ?_
    refine Flow.Go.taken T rfl rfl rfl (by decide) ?_
    refine Go.par h (i := 26) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
    rw [arg_full h]
    refine Go.par h (i := 17) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
    rw [arg_group h]
    refine Go.par h (i := 15) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
    rw [arg_heads h]
    refine Go.par h (i := 14) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
    rw [arg_blocks h]
    refine Go.seg h 45 [263, 262, 261, 260, 248, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383] [266, 267, 286, 290, 291, 296, 298, 308] rfl (by decide +kernel) ?_
    rintro f ⟨e339, e340, e341, e342, e343, e344, e345, e346, e347, e348, e349, e350, e351, e352, e353, e354, e355, e356, e357, e358, e359, e360, e361, e362, e363, e364, e365, e366, e367, e368, e369, e370, e371, e372, e373, e374, e375, e376, e377, e378, e379, e380, e381, e382, e383, -⟩
    have hx := tile_x h hL (blockNo h hL e339 e340) (cvt_field e341) (cvt_field e342) (.inr e343) e344 e345 e346 e347 e348 e349 e350 e352 e353 e354 e355 e356 e357 e358 e359 e360 e361
    obtain ⟨hb, hh⟩ := tile_hb h hL hx (cvt_field e365) (cvt_field e366) e351 e362 e363 e364 e367 e368 e369 e370 e371 e372 e373
    rw [show ([266, 267, 286, 290, 291, 296, 298, 308].map fun r => (r, f r)) = [(266, f 266), (267, f 267), (286, f 286), (290, f 290), (291, f 291), (296, f 296), (298, f 298), (308, f 308)] from rfl,
      hx.1, hb, hh, cvt_field e341, cvt_field e342, cvt_field e365, cvt_field e366, ceil128 (keys_wd h).1 (keys_wd h).2 e374 e375 e376 e377 e378 e379 e380 e381 e382 e383]
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 84992) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 8) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 24) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 101376) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 117760) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := AluOp.apply (.sub 32) [q.keys, q.queries]) rfl ?_
    refine Go.mapa h rfl rfl rfl (by rw [adr_eq]; decide) ?_
    refine Go.mapa h rfl rfl rfl (by rw [adr_eq]; decide) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := adr 68608) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
    rw [hr]
    have go := loop14 h hW hw r 0 m m (by omega)
    rw [show 2 * W.K k q t.1 0 = 0 from rfl] at go
    exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (go.mono (by omega))
  · unfold enough
    have : (r + 1) * (400 + 101 * ((q.keys + 127) / 128 + 1)) ≤ (q.nblocks + 1) * (400 * ((q.keys + 127) / 128 + 3)) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * 3 ≤ (q.nblocks + 1) * ((q.keys + 127) / 128 + 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_left_comm] at this
    omega
end Lachesis.FA4Causal
