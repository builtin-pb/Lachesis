import Kernels.SparseAttention.Geometry

/-! # Q copied from shared memory into Tensor Memory -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s i r z : Nat}

theorem cp_read (H : Setup k d) (hs : s < 3) (hi : i < 18) :
    (CpShape.s128x256b.words.mapM fun (r,j) =>
      (env k d t).bytes (.sp .shared) 4 4 ((kDesc s i).address false 4 r j)).map List.flatten =
        some (keys t.1 s i) := by
  let f (r z y : Nat) := sm t.1 (kv s (r%64) (feature (r/64) (16*i+z)) y)
  let g (q : Nat × Nat) := (List.range 4).map fun y => f q.1 (2*q.2 + y/2) (y%2)
  have read (q : Nat × Nat) (hq : q ∈ CpShape.s128x256b.words) :
      (env k d t).bytes (.sp .shared) 4 4 ((kDesc s i).address false 4 q.1 q.2) = some (g q) := by
    obtain ⟨r,z⟩ := q
    simp only [CpShape.words,CpShape.rows,CpShape.cols,List.mem_flatMap,List.mem_map,
      List.mem_range,Prod.mk.injEq] at hq
    obtain ⟨r, hr, z, hz, rfl, rfl⟩ := hq
    have ev : feature (r/64) (16*i+2*z) % 2 = 0 := by unfold feature; split <;> omega
    have bound : kv s (r%64) (feature (r/64) (16*i+2*z)) 0 + 4 ≤ smBytes := by
      have hh : kv s (r%64) (feature (r/64) (16*i+2*z)) 0 + 3 < smBytes := by
        rw [cp_byte hz (by decide)]
        apply kv_lt hs (by omega) _ (by decide)
        rw [Nat.add_assoc]
        exact feature_lt (by omega) hi (by omega)
      omega
    dsimp only
    rw [cp_at hi hr hz,H.bytesOwn t (.inl rfl) bound (by decide) (kv_align ev) (by decide)]
    apply congrArg some
    refine List.map_congr_left fun y hy => ?_
    rw [cp_byte hz (List.mem_range.mp hy),Nat.add_assoc (16*i)]
  rw [mapM_all read,Option.map_some,Option.some.injEq,← List.flatMap_def]
  have div (r z : Nat) : g (r,z) = (List.range 2).flatMap fun b =>
      (List.range 2).map fun y => f r (2*z+b) y := by rfl
  have pairs : List.range 16 = (List.range 8).flatMap fun z =>
      (List.range 2).map fun b => 2*z+b := by decide +kernel
  simp only [keys, rows16, CpShape.words, CpShape.cols, CpShape.rows, pairs,
    List.flatMap_assoc, List.flatMap_map, div]
  rfl

theorem cp_write (hi : i < 18) :
    (CpShape.s128x256b.words.map fun (r,j) =>
      tmemAt (qCol i) (CpShape.s128x256b.lane 0 r) j).mapM ((env k d t).locate (.sp .tmem) 1) =
        some (rectangle t.1 (qCol i) 128 8) := by
  simp only [CpShape.words, CpShape.rows, CpShape.cols, CpShape.lane, List.map_flatMap, List.map_map,
    Function.comp_def]
  exact q_span hi

/-- The complete unit in the copy instruction's only CTA. -/
theorem cp_step (H : Setup k d) (hs : s < 3) (hi : i < 18)
    {st : TState Nat} {rd sd : Src Nat} (hd : st.val (env k d t) rd = some (qCol i))
    (hw : st.val (env k d t) sd = some (kWord s i)) (u : Told) (v : Pick) :
    Instr.step (env k d t) st u v (.tcCp .s128x256b rd 0 sd) =
      some (⟨[[.issue (.tcCp true)]],
        [[⟨keys t.1 s i, .read .weak (.feed .src) (u.unit 0 0)⟩,
          ⟨rectangle t.1 (qCol i) 128 8, .copy 0⟩]]⟩, st.adv) := by
  have hsides : (env k d t).sides = some [.own] := by rw [H.program]; rfl
  have bound := q_range hi
  have base : tmemAt (qCol i) 0 0 = qCol i := by unfold tmemAt; omega
  have align : tmemCol (qCol i) % 4 = 0 := by unfold tmemCol; omega
  have one : (([Side.own] : List (Side Loc)).flatMap fun c =>
      CpShape.s128x256b.copies.map (c, ·)).zipIdx = [((Side.own,0),0)] := rfl
  simp only [Instr.step,hd,hw,base,k_decode s hs i hi,guard,align,↓reduceIte,hsides,one,
    List.mapM_cons,List.mapM_nil,Side.own,H.window t,Nat.zero_add,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some,cp_read (t := t) H hs hi,cp_write (k := k) (d := d) (t := t) hi,
    mapM_some_self]
  rfl

end Lachesis.SparseAttention.Layout
