import Kernels.FA4Causal.Tell
import Kernels.FA4Causal.ToldH

/-! # Warps 0 to 7 with their numbers: before the tiles, the end of a tile, and of all

A script wrote the steps, the control as in `Walk0a` to `Walk0d`.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem end_a {po : Post} (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8) {i g N S M : Nat} (hi : i < W.T)  {n m : Nat} {F : List Entry}
    (cont : ∀ m, Go (fun ns => po (⟨i + 1, N, 0, [S]⟩ :: ⟨i + 1, N, 1, [M]⟩ :: ns)) k d q t n 4419 m (([(1046, (i + 1) % 2), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1049, g % 2)] ++ heldV k q t)) F) :
    Go po k d q t (n + 51) 4368 m (([(1045, (g + i) % 2), (1046, i % 2), (1049, g % 2), (2249, ind (3 < wp t)), (2384, S), (1686, M)] ++ heldV k q t))
      (⟨i + 1, N, 0, .st fun l => scaleAt (wp t / 4) (rowOf (wp t) l)⟩ ::
        ⟨i + 1, N, 1, .st fun l => maxAt (wp t / 4) (rowOf (wp t) l)⟩ ::
        ⟨i + 1, N, 2, .bar 4376 (bar_ (wp t)) 64 false⟩ ::
        ⟨i + 1, N, 3, .wait answered (odd (i + 1))⟩ ::
        ⟨i + 1, N, 4, .told (W.resp i)⟩ ::
        ⟨i + 1, N, 5, .fence (.proxy (.sp .shared))⟩ ::
        ⟨i + 1, N, 6, .arrive noted 0⟩ ::
        F) := by
  have T := h.text t
  have hx : t.2.val < 256 := (Nat.div_lt_iff_lt_mul (by decide)).1 hw
  have hw' : t.2.val / 32 < 8 := hw
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hr := rw_lt hw hl
  refine Go.seg h 6 [1045, 1046, 1049, 2249, 2384, 1686, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048] [4596] rfl (by decide +kernel) ?_
  intro f501 A501 K501
  have k4596 : f501 4596 = adr (4 * (128 * (wp t / 4) + rowOf (wp t) (ln t))) := slot_ hx rfl (A501 4368 rfl) (A501 4369 rfl) (A501 4370 rfl) (A501 4371 rfl) (A501 4372 rfl) (A501 4373 rfl)
  refine Go.keep (b' := ([(4596, adr (4 * (128 * (wp t / 4) + rowOf (wp t) (ln t)))), (1045, (g + i) % 2), (1046, i % 2), (1049, g % 2), (2384, S), (1686, M)] ++ heldV k q t)) (Keeps.app (a := [(4596, adr (4 * (128 * (wp t / 4) + rowOf (wp t) (ln t)))), (1045, (g + i) % 2), (1046, i % 2), (1049, g % 2), (2384, S), (1686, M)]) ⟨congrArg some k4596, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  refine Go.st h rfl rfl (opd_adr (o := 4 * (128 * (wp t / 4) + rowOf (wp t) (ln t))) (n := 284) (o' := scaleAt (wp t / 4) (rowOf (wp t) (ln t))) rfl (by unfold scaleAt; omega) (by unfold rowOf; omega)) rfl (by unfold scaleAt rowOf smBytes; omega) rfl ?_
  refine Go.st h rfl rfl (opd_adr (o := 4 * (128 * (wp t / 4) + rowOf (wp t) (ln t))) (n := 1308) (o' := maxAt (wp t / 4) (rowOf (wp t) (ln t))) rfl (by unfold maxAt; omega) (by unfold rowOf; omega)) rfl (by unfold maxAt rowOf smBytes; omega) rfl ?_
  refine Go.bar h (i := bar_ (wp t)) rfl rfl rfl (by decide) (.inr ⟨rfl, rfl, by decide⟩) ?_
  refine Go.wait h rfl rfl (opd_adr (o := answered) (n := 0) rfl rfl (by unfold answered; omega)) rfl rfl (by unfold answered smBytes; omega) rfl (par_odd (m := i + 1) (by omega)) ?_
  refine Go.answer h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (opd_adr (o := answerAt) (n := 0) rfl rfl (by decide)) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.seg h 22 [4611, 4611, 4610, 4609, 4608, 4608, 4607, 4606, 4605, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 1045, 1046, 1049, 2384, 1686, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048] [1030, 4632] rfl (by decide +kernel) ?_
  intro f502 A502 K502
  obtain ⟨hn, hL⟩ : f502 4613 = W.block k t.1 (i + 1) ∧ W.block k t.1 (i + 1) < q.nblocks := crd_block (c := t.1) h hW hi (A502 4395 rfl) (A502 4396 rfl)
  have k1030 : f502 1030 = q.tileX (W.block k t.1 (i + 1)) := (tile_x h hL hn rfl rfl (.inl (A502 4397 rfl)) (A502 4398 rfl) (A502 4399 rfl) (A502 4400 rfl) (A502 4401 rfl) (A502 4402 rfl) (A502 4403 rfl) (A502 4404 rfl) (A502 4405 rfl) (A502 4406 rfl) (A502 4407 rfl) (A502 4408 rfl) (A502 4409 rfl) (A502 4410 rfl) (A502 4411 rfl) (A502 4412 rfl) (A502 4413 rfl) (A502 4414 rfl)).1
  have k4632 : f502 4632 = 1 := (A502 4416 rfl)
  refine Go.keep (b' := ([(4632, 1), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1046, i % 2), (1049, g % 2)] ++ heldV k q t)) (Keeps.app (a := [(4632, 1), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1046, i % 2), (1049, g % 2)]) ⟨congrArg some k4632, congrArg some k1030, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  refine Go.arrive h rfl rfl (.inr rfl) (opd_adr (o := noted) (n := 0) (o' := noted) rfl (by unfold noted; omega) (by unfold noted; omega)) rfl rfl (by unfold noted smBytes; omega) rfl rfl (by decide) fun v4633 => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := (i + 1) % 2) (flip_ _) ?_
  refine Go.keep (b' := ([(1046, (i + 1) % 2), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1049, g % 2)] ++ heldV k q t)) (Keeps.app (a := [(1046, (i + 1) % 2), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1049, g % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  exact cont _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem fin_a {po : Post} (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8) {z g : Nat}  {n m : Nat} {F : List Entry}
    (cont : ∀ m, Go po k d q t n 4427 m (([] ++ heldV k q t)) F) :
    Go po k d q t (n + 7) 4420 m (([(1045, (g + z + 1) % 2)] ++ heldV k q t))
      (⟨z + 1, 0, 0, .wait (heeded (wp t / 4)) (odd (g + z))⟩ ::
        ⟨z + 1, 0, 1, .bar 4426 2 416 false⟩ ::
        F) := by
  have T := h.text t
  have hx : t.2.val < 256 := (Nat.div_lt_iff_lt_mul (by decide)).1 hw
  have hw' : t.2.val / 32 < 8 := hw
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hr := rw_lt hw hl
  refine Go.seg h 5 [1045, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048] [4638] rfl (by decide +kernel) ?_
  intro f521 A521 K521
  have k4634 : f521 4634 = ind (3 < wp t) := hi_ (by omega) (A521 4420 rfl)
  have k4637 : f521 4637 = adr (8 * (wp t / 4)) := word_ hw k4634 (A521 4421 rfl) (A521 4422 rfl) (A521 4423 rfl)
  have k4638 : f521 4638 = adr (heeded (wp t / 4)) := plus_ (n := 192) k4637 (A521 4424 rfl) (by omega) (by unfold heeded; omega)
  refine Go.keep (b' := ([(4638, adr (heeded (wp t / 4))), (1045, (g + z + 1) % 2)] ++ heldV k q t)) (Keeps.app (a := [(4638, adr (heeded (wp t / 4))), (1045, (g + z + 1) % 2)]) ⟨congrArg some k4638, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  refine Go.wait h rfl rfl (opd_adr (o := heeded (wp t / 4)) (n := 0) rfl rfl (by unfold heeded; omega)) rfl rfl (by unfold heeded smBytes; omega) rfl (par_odd (m := g + z) (by omega)) ?_
  refine Go.bar h (i := 2) rfl rfl rfl (by decide) (.inr ⟨rfl, rfl, by decide⟩) ?_
  refine Go.keep (b' := ([] ++ heldV k q t)) (Keeps.app (a := []) trivial (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  exact cont _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem begin0 {po : Post} (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8)  {n m : Nat} {F : List Entry}
    (cont : ∀ m, Go po k d q t n 1432 m (([(1049, 0), (1048, AluOp.apply (.pack 32) [sc k, sc k]), (1047, sc k), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t)) F) :
    Go po k d q t (n + 52) 1380 m (([] ++ base k q t))
      (⟨0, 30, 0, .regs 1383⟩ ::
        ⟨0, 30, 1, .bar 1384 2 416 true⟩ ::
        F) := by
  have T := h.text t
  have hx : t.2.val < 256 := (Nat.div_lt_iff_lt_mul (by decide)).1 hw
  have hw' : t.2.val / 32 < 8 := hw
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hr := rw_lt hw hl
  refine Go.par h (i := 26) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_full h]
  refine Go.par h (i := 15) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_heads h]
  refine Go.par h (i := 14) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_blocks h]
  refine Go.regs h rfl rfl ?_
  refine Go.bar h (i := 2) rfl rfl rfl (by decide) (.inl ⟨rfl, rfl⟩) ?_
  refine Go.seg h 41 [1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [1003, 1011, 1012, 1030, 1040, 1043] rfl (by decide +kernel) ?_
  intro f541 A541 K541
  have k1003 : f541 1003 = ind (3 < wp t) := hi_ (by omega) (A541 1385 rfl)
  have hn : f541 1010 = t.1 := blockNo h (h.cta t) (A541 1391 rfl) (A541 1392 rfl)
  have k1011 : f541 1011 = (k.arg 22).field 8 1 := cvt_field (A541 1393 rfl)
  have k1012 : f541 1012 = (k.arg 22).field 9 1 := cvt_field (A541 1394 rfl)
  have k1030 : f541 1030 = q.tileX t.1 := (tile_x h (h.cta t) hn k1011 k1012 (.inr (A541 1395 rfl)) (A541 1396 rfl) (A541 1397 rfl) (A541 1398 rfl) (A541 1399 rfl) (A541 1400 rfl) (A541 1401 rfl) (A541 1402 rfl) (A541 1403 rfl) (A541 1404 rfl) (A541 1405 rfl) (A541 1406 rfl) (A541 1407 rfl) (A541 1408 rfl) (A541 1409 rfl) (A541 1410 rfl) (A541 1411 rfl) (A541 1412 rfl)).1
  have k1040 : f541 1040 = wd (((q.keys : Int) + 127) / 128) := ceil128 (keys_wd h).1 (keys_wd h).2 (A541 1413 rfl) (A541 1414 rfl) (A541 1415 rfl) (A541 1416 rfl) (A541 1417 rfl) (A541 1418 rfl) (A541 1419 rfl) (A541 1420 rfl) (A541 1421 rfl) (A541 1422 rfl)
  have k1043 : f541 1043 = (bar_ (wp t)).val := bar_no hw k1003 (A541 1386 rfl) (A541 1387 rfl) (A541 1388 rfl) (A541 1389 rfl) (A541 1390 rfl) (A541 1423 rfl) (A541 1424 rfl) (A541 1425 rfl)
  refine Go.keep (b' := ([(1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t)) (Keeps.app (a := [(1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)]) ⟨congrArg some k1043, congrArg some k1040, congrArg some k1030, congrArg some k1012, congrArg some k1011, congrArg some k1003, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  refine Go.mapa h rfl rfl rfl (by rw [adr_eq]; decide) ?_
  refine Go.seg h 2 [1044, 1043, 1040, 1030, 1012, 1011, 1003, 1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [1045, 1046] rfl (by decide +kernel) ?_
  intro f542 A542 K542
  have k1045 : f542 1045 = 1 := (A542 1427 rfl)
  have k1046 : f542 1046 = 0 := (A542 1428 rfl)
  refine Go.keep (b' := ([(1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t)) (Keeps.app (a := [(1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)]) ⟨congrArg some k1046, congrArg some k1045, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  refine Go.par h (i := 9) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.seg h 2 [1047, 1046, 1045, 1044, 1043, 1040, 1030, 1012, 1011, 1003, 1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [1048, 1049] rfl (by decide +kernel) ?_
  intro f543 A543 K543
  have k1048 : f543 1048 = AluOp.apply (.pack 32) [sc k, sc k] := (A543 1430 rfl)
  have k1049 : f543 1049 = 0 := (A543 1431 rfl)
  refine Go.keep (b' := ([(1049, 0), (1048, AluOp.apply (.pack 32) [sc k, sc k]), (1047, sc k), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t)) (Keeps.app (a := [(1049, 0), (1048, AluOp.apply (.pack 32) [sc k, sc k]), (1047, sc k), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)]) ⟨congrArg some k1049, congrArg some k1048, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  refine Go.keep (b' := ([(1049, 0), (1048, AluOp.apply (.pack 32) [sc k, sc k]), (1047, sc k), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t)) (Keeps.app (a := [(1049, 0), (1048, AluOp.apply (.pack 32) [sc k, sc k]), (1047, sc k), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  exact cont _
end Lachesis.FA4Causal.V
