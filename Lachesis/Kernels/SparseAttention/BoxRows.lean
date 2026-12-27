import Kernels.SparseAttention.BoxGather

/-! # A complete gather, before partition into copied and zero-filled bytes -/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {d : KDecoded} {s u g r t i : Nat}

def coords (k : KLaunch) (r t u g i : Nat) :=
  (List.range 4).map fun v => [((64*i : Nat) : Int), toInt 32 (source k r t u g v)]

theorem gather_rows (H : Setup k d) (hi : i < 8) :
    (entry k 3).2.rows (coords k r t u g i) (adr (start s u g i)) =
      some (pairs (indices 4 64) (live k r t u g) (fetched k r t u g i) (landed s u g i)) := by
  let f (v : Nat) := [((64*i : Nat) : Int), toInt 32 (source k r t u g v)]
  let box (v : Nat) := (List.range 64).flatMap fun e => (List.range 2).map fun y =>
    (if source k r t u g v < pool k then
      some (Arr.kv.addr k + 2*(576*source k r t u g v + (64*i+e)) + y) else none,
      adr (Layout.kv s (first u g+v) (64*i+e) y))
  have boxes : (List.range 4).mapM (fun v => (entry k 3).2.bytes (f v)
      (adr (start s u g i) + v*(entry k 3).2.pitch)) = some ((List.range 4).map box) := by
    refine mapM_all fun v _ => ?_
    rw [show (entry k 3).2.pitch = 128 from rfl,
      show adr (start s u g i) + v*128 = adr (65536*s + 8192*i + 128*(first u g+v)) by
        unfold adr start; omega]
    exact gather_box H hi _ (word_lt k _) s (first u g+v)
  rw [Tmap.rows,show (coords k r t u g i).zipIdx = (List.range 4).map (fun v => (f v,v)) from rfl,
    List.mapM_map]
  dsimp only [Function.comp_def]
  rw [boxes,Option.map_some,Option.some.injEq,← List.flatMap_def]
  simp only [pairs, indices, List.map_flatMap,List.map_map,Function.comp_def,live,fetched,landed,box,
    decide_eq_true_eq]

theorem gather_credit :
    (pairs (indices 4 64) (live k r t u g) (fetched k r t u g i) (landed s u g i)).length = 512 := by
  rw [pairs,List.length_map,length_indices]

theorem gather_in (H : Setup k d) (th : Thread k) (hi : i < 8) {q : Nat × Nat × Nat}
    (hq : q ∈ indices 4 64) (hv : live k r t u g q = true) :
    (env k d th).locate (.sp .global) 1 (fetched k r t u g i q) =
      some (hostAt k (fetched k r t u g i q)) := by
  obtain ⟨-,he,hy⟩ := mem_indices.mp hq
  have := of_decide_eq_true hv
  apply global H th .kv
  unfold fetched
  simp only [Arr.size]
  omega

theorem gather_bound (hs : s < 3) (hu : u < 4) (hg : g < 4) (hi : i < 8)
    {q : Nat × Nat × Nat} (hq : q ∈ indices 4 64) : landed s u g i q < smBytes := by
  obtain ⟨hv,he,hy⟩ := mem_indices.mp hq
  exact Layout.kv_lt hs (owns hu hg hv).1 (by omega) hy

theorem start_ok (hs : s < 3) (hu : u < 4) (hg : g < 4) (hi : i < 8) :
    start s u g i < smBytes ∧ start s u g i % 128 = 0 := by
  unfold start first smBytes; omega

theorem target_ok (hs : s < 3) (hi : i < 8) :
    target s i + 8 ≤ smBytes ∧ target s i % 8 = 0 := by unfold target smBytes; omega

end Lachesis.SparseAttention.Box
