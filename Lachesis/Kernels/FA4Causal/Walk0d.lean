import Kernels.FA4Causal.Walk0c

/-! # Warps 0 to 7 turn scores into probabilities: the end of a tile, and of all

A script wrote the steps.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World}

set_option maxRecDepth 20000 in
theorem end_a (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8) {i g N : Nat} (hi : i < W.T) {n m : Nat} {f : Nat → Nat} {F : List Entry}
    (cont : ∀ f m, Go k d q t n 4419 m (([(1046, (i + 1) % 2), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1049, g % 2)] ++ held0 k q t) ++ fr [1047, 1048] f) F) :
    Go k d q t (n + 51) 4368 m (([(1045, (g + i) % 2), (1046, i % 2), (1049, g % 2), (2249, ind (3 < wp t))] ++ held0 k q t) ++ fr [1047, 1048, 1686, 2384] f)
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
  refine Go.seg h 6 [1045, 1046, 1049, 2249, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384] [4368, 4369, 4370, 4371, 4372, 4373] [4596] rfl (by decide +kernel) ?_
  rintro f1 ⟨e4368, e4369, e4370, e4371, e4372, e4373, -⟩
  have k4596 : f1 4596 = adr (4 * (128 * (wp t / 4) + rowOf (wp t) (ln t))) := slot_ hx rfl e4368 e4369 e4370 e4371 e4372 e4373
  refine Go.slim [4596, 1045, 1046, 1049, 2249, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384] [1047, 1048, 1686, 2384] rfl (by decide +kernel) (b' := [(4596, adr (4 * (128 * (wp t / 4) + rowOf (wp t) (ln t)))), (1045, (g + i) % 2), (1046, i % 2), (1049, g % 2)] ++ held0 k q t) (Keeps.app (a := [(4596, adr (4 * (128 * (wp t / 4) + rowOf (wp t) (ln t)))), (1045, (g + i) % 2), (1046, i % 2), (1049, g % 2)]) ⟨congrArg some k4596, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f2 => ?_
  refine Go.st h rfl rfl (opd_adr (o := 4 * (128 * (wp t / 4) + rowOf (wp t) (ln t))) (n := 284) (o' := scaleAt (wp t / 4) (rowOf (wp t) (ln t))) rfl (by unfold scaleAt; omega) (by unfold rowOf; omega)) rfl (by unfold scaleAt rowOf smBytes; omega) rfl ?_
  refine Go.st h rfl rfl (opd_adr (o := 4 * (128 * (wp t / 4) + rowOf (wp t) (ln t))) (n := 1308) (o' := maxAt (wp t / 4) (rowOf (wp t) (ln t))) rfl (by unfold maxAt; omega) (by unfold rowOf; omega)) rfl (by unfold maxAt rowOf smBytes; omega) rfl ?_
  refine Go.bar h (i := bar_ (wp t)) rfl rfl rfl (by decide) (.inr ⟨rfl, rfl, by decide⟩) ?_
  refine Go.wait h rfl rfl (opd_adr (o := answered) (n := 0) rfl rfl (by unfold answered; omega)) rfl rfl (by unfold answered smBytes; omega) rfl (par_odd (m := i + 1) (by omega)) ?_
  refine Go.answer h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (opd_adr (o := answerAt) (n := 0) rfl rfl (by decide)) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.seg h 22 [4611, 4611, 4610, 4609, 4608, 4608, 4607, 4606, 4605, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 1045, 1046, 1049, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384] [4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4416] [1030, 4632] rfl (by decide +kernel) ?_
  rintro f3 ⟨e4395, e4396, e4397, e4398, e4399, e4400, e4401, e4402, e4403, e4404, e4405, e4406, e4407, e4408, e4409, e4410, e4411, e4412, e4413, e4414, e4416, -⟩
  obtain ⟨hl, hL⟩ : f3 4613 = W.block k t.1 (i + 1) ∧ W.block k t.1 (i + 1) < q.nblocks := crd_block (c := t.1) h hW hi e4395 e4396
  have k1030 : f3 1030 = q.tileX (W.block k t.1 (i + 1)) := (tile_x h hL hl rfl rfl (.inl e4397) e4398 e4399 e4400 e4401 e4402 e4403 e4404 e4405 e4406 e4407 e4408 e4409 e4410 e4411 e4412 e4413 e4414).1
  have k4632 : f3 4632 = 1 := e4416
  refine Go.slim [1030, 4632, 4611, 4611, 4610, 4609, 4608, 4608, 4607, 4606, 4605, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 1045, 1046, 1049, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384] [1047, 1048] rfl (by decide +kernel) (b' := [(4632, 1), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1046, i % 2), (1049, g % 2)] ++ held0 k q t) (Keeps.app (a := [(4632, 1), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1046, i % 2), (1049, g % 2)]) ⟨congrArg some k4632, congrArg some k1030, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f4 => ?_
  refine Go.arrive h rfl rfl (.inr rfl) (opd_adr (o := noted) (n := 0) (o' := noted) rfl (by unfold noted; omega) (by unfold noted; omega)) rfl rfl (by unfold noted smBytes; omega) rfl rfl (by decide) fun v4633 => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := (i + 1) % 2) (flip_ _) ?_
  refine Go.slim [1046, 4633, 4632, 1030, 4601, 1045, 1046, 1049, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048] [1047, 1048] rfl (by decide +kernel) (b' := [(1046, (i + 1) % 2), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1049, g % 2)] ++ held0 k q t) (Keeps.app (a := [(1046, (i + 1) % 2), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, (g + i) % 2), (1049, g % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f5 => cont _ _

set_option maxRecDepth 20000 in
theorem fin_a (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8) {z g : Nat} {n m : Nat} {f : Nat → Nat} {F : List Entry}
    (cont : ∀ f m, Go k d q t n 4427 m (([] ++ held0 k q t) ++ fr [] f) F) :
    Go k d q t (n + 7) 4420 m (([(1045, (g + z + 1) % 2)] ++ held0 k q t) ++ fr [] f)
      (⟨z + 1, 0, 0, .wait (heeded (wp t / 4)) (odd (g + z))⟩ ::
        ⟨z + 1, 0, 1, .bar 4426 2 416 false⟩ ::
        F) := by
  have T := h.text t
  have hx : t.2.val < 256 := (Nat.div_lt_iff_lt_mul (by decide)).1 hw
  have hw' : t.2.val / 32 < 8 := hw
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.seg h 5 [1045, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044] [4420, 4421, 4422, 4423, 4424] [4638] rfl (by decide +kernel) ?_
  rintro f1 ⟨e4420, e4421, e4422, e4423, e4424, -⟩
  have k4634 : f1 4634 = ind (3 < wp t) := hi_ (by omega) e4420
  have k4637 : f1 4637 = adr (8 * (wp t / 4)) := word_ hw k4634 e4421 e4422 e4423
  have k4638 : f1 4638 = adr (heeded (wp t / 4)) := plus_ (n := 192) k4637 e4424 (by omega) (by unfold heeded; omega)
  refine Go.slim [4638, 1045, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044] [] rfl (by decide +kernel) (b' := [(4638, adr (heeded (wp t / 4))), (1045, (g + z + 1) % 2)] ++ held0 k q t) (Keeps.app (a := [(4638, adr (heeded (wp t / 4))), (1045, (g + z + 1) % 2)]) ⟨congrArg some k4638, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f2 => ?_
  refine Go.wait h rfl rfl (opd_adr (o := heeded (wp t / 4)) (n := 0) rfl rfl (by unfold heeded; omega)) rfl rfl (by unfold heeded smBytes; omega) rfl (par_odd (m := g + z) (by omega)) ?_
  refine Go.bar h (i := 2) rfl rfl rfl (by decide) (.inr ⟨rfl, rfl, by decide⟩) ?_
  refine Go.slim [4639, 4638, 1045, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044] [] rfl (by decide +kernel) (b' := [] ++ held0 k q t) (Keeps.app (a := []) trivial (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f3 => cont _ _

set_option maxRecDepth 20000 in
theorem begin0 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8) {n m : Nat} {f : Nat → Nat} {F : List Entry}
    (cont : ∀ f m, Go k d q t n 1432 m (([(1049, 0), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t) ++ fr [1047, 1048] f) F) :
    Go k d q t (n + 52) 1380 m (([] ++ base k q t) ++ fr [] f)
      (⟨0, 30, 0, .regs 1383⟩ ::
        ⟨0, 30, 1, .bar 1384 2 416 true⟩ ::
        F) := by
  have T := h.text t
  have hx : t.2.val < 256 := (Nat.div_lt_iff_lt_mul (by decide)).1 hw
  have hw' : t.2.val / 32 < 8 := hw
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.par h (i := 26) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_full h]
  refine Go.par h (i := 15) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_heads h]
  refine Go.par h (i := 14) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [arg_blocks h]
  refine Go.regs h rfl rfl ?_
  refine Go.bar h (i := 2) rfl rfl rfl (by decide) (.inl ⟨rfl, rfl⟩) ?_
  refine Go.seg h 41 [1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [1385, 1386, 1387, 1388, 1389, 1390, 1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403, 1404, 1405, 1406, 1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416, 1417, 1418, 1419, 1420, 1421, 1422, 1423, 1424, 1425] [1003, 1011, 1012, 1030, 1040, 1043] rfl (by decide +kernel) ?_
  rintro f1 ⟨e1385, e1386, e1387, e1388, e1389, e1390, e1391, e1392, e1393, e1394, e1395, e1396, e1397, e1398, e1399, e1400, e1401, e1402, e1403, e1404, e1405, e1406, e1407, e1408, e1409, e1410, e1411, e1412, e1413, e1414, e1415, e1416, e1417, e1418, e1419, e1420, e1421, e1422, e1423, e1424, e1425, -⟩
  have k1003 : f1 1003 = ind (3 < wp t) := hi_ (by omega) e1385
  have hl : f1 1010 = t.1 := blockNo h (h.cta t) e1391 e1392
  have k1011 : f1 1011 = (k.arg 22).field 8 1 := cvt_field e1393
  have k1012 : f1 1012 = (k.arg 22).field 9 1 := cvt_field e1394
  have k1030 : f1 1030 = q.tileX t.1 := (tile_x h (h.cta t) hl k1011 k1012 (.inr e1395) e1396 e1397 e1398 e1399 e1400 e1401 e1402 e1403 e1404 e1405 e1406 e1407 e1408 e1409 e1410 e1411 e1412).1
  have k1040 : f1 1040 = wd (((q.keys : Int) + 127) / 128) := ceil128 (keys_wd h).1 (keys_wd h).2 e1413 e1414 e1415 e1416 e1417 e1418 e1419 e1420 e1421 e1422
  have k1043 : f1 1043 = (bar_ (wp t)).val := bar_no hw k1003 e1386 e1387 e1388 e1389 e1390 e1423 e1424 e1425
  refine Go.slim [1003, 1011, 1012, 1030, 1040, 1043, 1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [] rfl (by decide +kernel) (b' := [(1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t) (Keeps.app (a := [(1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)]) ⟨congrArg some k1043, congrArg some k1040, congrArg some k1030, congrArg some k1012, congrArg some k1011, congrArg some k1003, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f2 => ?_
  refine Go.mapa h rfl rfl rfl (by rw [adr_eq]; decide) ?_
  refine Go.seg h 2 [1044, 1043, 1040, 1030, 1012, 1011, 1003, 1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [1427, 1428] [1045, 1046] rfl (by decide +kernel) ?_
  rintro f3 ⟨e1427, e1428, -⟩
  have k1045 : f3 1045 = 1 := e1427
  have k1046 : f3 1046 = 0 := e1428
  refine Go.slim [1045, 1046, 1044, 1043, 1040, 1030, 1012, 1011, 1003, 1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [] rfl (by decide +kernel) (b' := [(1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t) (Keeps.app (a := [(1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)]) ⟨congrArg some k1046, congrArg some k1045, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f4 => ?_
  refine Go.par h (i := 9) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.seg h 2 [1047, 1046, 1045, 1044, 1043, 1040, 1030, 1012, 1011, 1003, 1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [1431] [1048, 1049] rfl (by decide +kernel) ?_
  rintro f5 ⟨e1431, -⟩
  have k1049 : f5 1049 = 0 := e1431
  refine Go.slim [1048, 1049, 1047, 1046, 1045, 1044, 1043, 1040, 1030, 1012, 1011, 1003, 1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136] [1047, 1048] rfl (by decide +kernel) (b' := [(1049, 0), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t) (Keeps.app (a := [(1049, 0), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)]) ⟨congrArg some k1049, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f6 => ?_
  refine Go.slim [1049, 1046, 1045, 1044, 1043, 1040, 1030, 1012, 1011, 1003, 1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136, 1047, 1048] [1047, 1048] rfl (by decide +kernel) (b' := [(1049, 0), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)] ++ base k q t) (Keeps.app (a := [(1049, 0), (1046, 0), (1045, 1), (1044, adr 2344), (1043, (bar_ (wp t)).val), (1040, wd (((q.keys : Int) + 127) / 128)), (1030, q.tileX t.1), (1012, (k.arg 22).field 9 1), (1011, (k.arg 22).field 8 1), (1003, ind (3 < wp t)), (1002, q.blocks), (1001, q.heads), (1000, q.pairs / q.group)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f7 => cont _ _
end Lachesis.FA4Causal
