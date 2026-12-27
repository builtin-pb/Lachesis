import Kernels.SparseAttention.BoxQ

/-! # Stores of the eight output strips. Every 16-byte atom is whole. -/

namespace Lachesis.SparseAttention
open Front Flow Box

def Tree.oStore (k : KLaunch) (c r s i : Nat) : Tree → Tree :=
  Tree.record none fun w =>
    storeRec (Head.out.bank c s i) (Head.out.host k r i) (w.unit 0 1)

private theorem out_whole {k : KLaunch} {r i : Nat} (hi : i < 8) :
    (entry k Head.out.idx).2.endsWhole ((Head.out.point r i).headD 0) = true := by
  have mask : min (512-64*i) 64 = 64 := by omega
  simp [Tmap.endsWhole,Head.shapes,Head.point,Head.width,Head.strips,
    show (entry k Head.out.idx).2.pack = 1 from rfl]
  rw [show (64*(i : Int)).toNat = 64*i by omega,mask]

private theorem out_read {k : KLaunch} {d : KDecoded} {t : Thread k}
    {r s i : Nat} (H : Setup k d) (hs : s < 3) (hi : i < 8) :
    let ps := pairs (indices 64 Head.out.width) (fun _ => true)
      (Head.out.atGlobal k r i) (Head.out.atShared s i)
    (ps.filterMap fun q => q.1.map fun _ => q.2).mapM ((env k d t).locate (.sp .shared) 1) =
      some (Head.out.bank t.1 s i) := by
  simp only [pairs,Head.bank,List.filterMap_map,Function.comp_def,↓reduceIte,Option.map_some,
    List.filterMap_eq_map',List.mapM_map]
  refine mapM_all fun j hj => ?_
  obtain ⟨h,e,y⟩ := j
  exact H.own t (.inl rfl) (Head.shared (a := .out) hs hi hj) (Nat.mod_one _) (Nat.mod_one _)

theorem Walk.oStore {k : KLaunch} {d : KDecoded} {t : Thread k}
    {r s i n pc m : Nat} {b : Regs} {q : Tree}
    {dst src x y z : Src Nat}
    (H : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.cpBulk (.sp .global) (.sp .shared) dst src
      (.tile [[x,y,z]]) none none false))
    (hr : r < rows k) (hs : s < 3) (hi : i < 8)
    (hm : opd 0 b dst = some (place 896))
    (ha : opd 0 b src = some (adr (Head.out.start s i)))
    (hx : opd 0 b x = some (64*i)) (hy : opd 0 b y = some 0) (hz : opd 0 b z = some r)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.oStore k t.1 r s i q) := by
  refine record H (after := fun _ _ st => st.adv) hp hc ?_ (fun _ _ _ h => ⟨_,h.next,cont⟩)
  intro st h w v
  have T := H.ofText t
  have hm := h.kn.opd T hm
  have ha := h.kn.opd T ha
  have hx := h.kn.opd T hx
  have hy := h.kn.opd T hy
  have hz := h.kn.opd T hz
  have pt : [x,y,z].map (fun a => toInt 32 (st.num (env k d t) a)) = Head.out.point r i := by
    simp only [List.map_cons,List.map_nil,TState.num_of_val hx,TState.num_of_val hy,TState.num_of_val hz]
    exact Head.xyz (a := .out) H hr hi
  have ht := Head.base_ok (a := .out) hs hi
  obtain ⟨ld,-⟩ := Head.move (t := t) (a := .out) H (.inl rfl) hr hs hi
  refine step_cpTileStore_some (m := (entry k Head.out.idx).2) w v ?_ (valid H t _).2 rfl ?_ rfl
    ?_ ?_ ?_ (out_read H hs hi) ld ?_
  · rw [TState.num_of_val hm]; exact lookup H t Head.out.idx
  · rw [TState.num_of_val ha,H.own t (.inl rfl) ht.1 ht.2 (by decide)]; rfl
  · intro a hu
    apply Head.nonnegative .out r i
    rw [← pt]
    exact List.mem_map.mpr ⟨_,hu,rfl⟩
  · rw [pt]; exact out_whole hi
  · rw [pt,TState.num_of_val ha]; exact Head.bytes H hr hi
  · simp [hm,ha,hx,hy,hz]

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.oStore
