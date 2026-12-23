import Proofs.FA4Clc.Matrix.Trace
import Proofs.FA4Clc.Write.Storage

/-!
# The unit issued by each matrix step

The shared descriptors place Q, K and V in the same 16-bit layout.
The bf16 instruction descriptor is read by the model at the actual
step. The lane transfers have one access per register.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow Flow.Barriers
open FA4 (Point Profile Thread)
open FA4.Matrix (Engine Lane LaneOp Marker reads inTile tileBytes qBase kvBase
  q_in_tile k_in_tile v_in_tile dest_ne)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {t : Thread ℓ}
  {p : Point} {m : Marker} {r : StepOut Loc} {n j : Nat} {o : Bool} {op : LaneOp}

private theorem operand {v base c u : Nat} {tr : Bool}
    (space : Footprints.Holds Out.storage d ℓ) (ok : inTile v tr base) (fit : base+32768 ≤ 232448) :
    shared_operand (ℓ.env d c u) .f16 v tr 128 (tileBytes c v tr) := by
  obtain ⟨dc,hd,he⟩ := inTile.placed ok
  refine ⟨dc,hd,?_⟩
  simp only [tileBytes,hd,Option.toList_some,List.flatMap_singleton]
  apply mapM_some
  intro a ha
  have := he a ha
  exact Footprints.locate space (.inl rfl) (by change 1024 ≤ a; omega)
    (by change a < 1024+232448; omega) (by unfold PTX.ctaSharedWindow; omega)
    (Nat.mod_one _) (Nat.mod_one _)

theorem operands (space : Footprints.Holds Out.storage d ℓ) (b : Block w) (o : Bool) (hj : j < 8)
    (c u : Nat) :
    let x := b.product o j
    (ℓ.env d c u).mmaCells x = some (FA4.Matrix.dest c x) ∧ (ℓ.env d c u).mmaReads x = some (reads c x) := by
  intro x
  have hg := b.hg
  have hm : x.m = 128 := by cases o <;> rfl
  have hn : x.n = 128 := by cases o <;> rfl
  have hw : x.masks = [] := by cases o <;> rfl
  have ha : x.d + x.n ≤ 512 := by
    rw [hn]
    cases o
    · change 128*b.g + 128 ≤ 512
      omega
    · change 256+128*b.g + 128 ≤ 512
      omega
  have hd : (ℓ.env d c u).mmaCells x = some (FA4.Matrix.dest c x) := by
    rw [locate_D ℓ d c u (off := 0) (a := x.d) (by simp) _ ha]
    · simp [FA4.Matrix.dest,rectangle,Mma.cells_of_masks hw,Mma.dRow,hm,hn,List.map_flatMap,Function.comp_def]
    · rintro ⟨r,n⟩ hp
      simpa [Mma.dRow,hm] using (Mma.mem_cells.1 hp).1
  refine ⟨hd,mmaReads_at (KLaunch.window_one space.1 _ _ _) (by cases o <;> rfl)
    (by cases o <;> rfl) ?_ ?_ hd (dest_ne c _)⟩
  · cases o
    · exact operand space (q_in_tile hg hj) (by unfold qBase; omega)
    · simp only [x,Block.product,Paths.product,FA4.Matrix.pv,FA4.Matrix.left,FA4.Matrix.shape,
        MmaKind.k,MmaKind.bits,↓reduceIte]
      exact locate_span ℓ d c u (m := 128) (n := 8) (a := 64+128*b.g+8*j)
        (by decide) (by omega)
  · have hs : (2*b.phase + o.toNat)%3 < 3 := Nat.mod_lt _ (by decide)
    have h : kvBase ((2*b.phase + o.toNat)%3) + 32768 ≤ 232448 := by unfold kvBase; omega
    cases o
    · exact operand space (k_in_tile hs hj) h
    · exact operand space (v_in_tile hs hj) h

private theorem bit (b : Bool) : (b.toNat != 0) = b := by cases b <;> rfl

private theorem mmaOf {e : Env Nat Loc} {s : State} {i : Instr Nat} {ds : List Nat}
    (h : Matches e s i (b.mulEffect o j) ds) (hj : j < 8) :
    ∃ u a aT v q en, i = .mma .f16 u 0 a aT v q [] none en ∧
      e.mmaOf s .f16 u 0 a aT v q [] none en = some (b.product o j) := by
  have hg := b.hg
  have h := h.matrix
  cases o <;> simp only [Block.mulEffect,Paths.operands,Bool.false_eq_true,↓reduceIte,mapM_head] at h <;>
    obtain ⟨u,a,v,q,en,rfl,hu,ha,hv,hq,hen,_⟩ := h
  · refine ⟨u,a,none,v,q,en,rfl,?_⟩
    have hd : ((b.product false j).d + 0) % 2^32 = (b.product false j).d :=
      Nat.mod_eq_of_lt (by change 128*b.g < 2^32; omega)
    unfold Block.product at hd
    simp only [Env.mmaOf,tmemAt_zero_row,hu,ha,hv,hq,hen,List.mapM_nil,Option.pure_def,Option.bind_eq_bind,
      Option.bind_some,hd,bit]
    rfl
  · refine ⟨u,a,some (8*j),v,q,en,rfl,?_⟩
    have hd : ((b.product true j).d + 0) % 2^32 = (b.product true j).d :=
      Nat.mod_eq_of_lt (by change 256+128*b.g < 2^32; omega)
    have hA : (64+128*b.g+8*j) % 2^32 = 64+128*b.g+8*j := Nat.mod_eq_of_lt (by omega)
    unfold Block.product at hd
    simp only [Env.mmaOf,tmemAt_zero_row,hu,ha,hv,hq,hen,List.mapM_nil,Option.pure_def,Option.bind_eq_bind,
      Option.bind_some,hd,hA,bit]
    rfl

theorem Trace.mul_step (T : Trace w f tape)
    (hi : (runs t)[n]? = some r) (eng : Engine f w.home.val t) (hj : j < 8)
    (hp : f.pos t n = b.mul o j) :
    let e := (ℓ.prog d).env t
    ∃ s s' u a aT v q en cs, e.mmaOf s .f16 u 0 a aT v q [] none en = some (b.product o j) ∧
      Instr.step e s (.mma .f16 u 0 a aT v q [] none en) cs = some (r,s') := by
  obtain ⟨i,ds,⟨g,hg,hon⟩,hm⟩ := T.mul b eng hj (List.getElem?_eq_some_iff.mp hi).1 hp
  obtain ⟨u,a,aT,v,q,en,rfl,hx⟩ := mmaOf hm hj
  have hv := (tape t).step hi
  obtain ⟨cs,he⟩ := took hg hon hv.fault hv
  exact ⟨_,_,_,_,_,_,_,_,_,hx,he⟩

theorem Trace.mul_record (T : Trace w f tape) (unpaired : d.paired = false)
    (space : Footprints.Holds Out.storage d ℓ)
    (hi : (runs t)[n]? = some r) (eng : Engine f w.home.val t) (hj : j < 8)
    (hp : f.pos t n = b.mul o j) :
    let x := b.product o j
    x.Record (reads t.1 x) (FA4.Matrix.dest t.1 x) r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hx,he⟩ := T.mul_step hi eng hj hp
  obtain ⟨hd,hr⟩ := operands space b o hj t.1 t.2
  exact (mma_record (Warp.env_pair unpaired t) hx hr hd (dest_ne _ _) he).2

def LaneRecord (t : Thread ℓ) (a : Lane) (r : StepOut Loc) : Prop :=
  r.own[0]? = some [.issue a.op.issue] ∧
  ∃ u : List (Access Loc Nat .unit), r.unit = [u] ∧ u.length = a.n ∧
    ∀ j : Nat, j < a.n →
      let l : Loc := .cell t.1 (t.2.val%128) (a.col+j)
      if a.op.write then ∃ n, u[j]? = some ⟨[l],.write .weak n⟩
      else ∃ v, u[j]? = some ⟨[l],.read .weak (.feed .tmem) v⟩

theorem Trace.lane_record (T : Trace w f tape) (live : ((tape t).st (n+1)).fault = false)
    (hi : (runs t)[n]? = some r) (home : t.1 = w.home)
    (valid : Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z) (hp : f.pos t n = b.lane op j) :
    LaneRecord t ⟨op,b.g,j⟩ r := by
  obtain ⟨i,ds,⟨g,hg,hon⟩,hm⟩ := T.lane b home valid (List.getElem?_eq_some_iff.mp hi).1 hp
  have hv := (tape t).step hi
  have ht := took hg hon hv.fault hv
  let a : Lane := ⟨op,b.g,j⟩
  have size : a.col + a.n ≤ 512 := valid.bounds
  let addr := 2^16*(32*(t.2.val/32%4)) + a.col
  have mod : (addr + 0)%2^32 = 2^16*(32*(t.2.val/32%4)) + a.col :=
    Nat.mod_eq_of_lt (by unfold addr; omega)
  have h := hm.matrix
  change LaneRecord t a r
  cases hw : op.write with
  | false =>
    simp only [Block.laneEffect,hw,Bool.false_eq_true,↓reduceIte,mapM_head] at h
    obtain ⟨src,rfl,hn,hb,_⟩ := h
    change ds.length = a.n at hn
    change ((tape t).st n).val (ℓ.env d t.1 t.2) src = some addr at hb
    obtain ⟨⟨mt,vs⟩,step⟩ := ht
    obtain ⟨len,-,rfl,-⟩ := tc_load_step hb mod (by rwa [hn] : a.col + ds.length ≤ 512) step live
    refine ⟨by simp [a,LaneOp.issue,hw],_,rfl,by rw [fragment_length,len,hn],?_⟩
    intro k hk
    change a.op.write = false at hw
    rw [hw]
    obtain ⟨v,-,he⟩ := fragment_has (xs := vs) (c := t.1) (t := t.2) (a := a.col)
      (op := fun v => .read .weak (.feed .tmem) v.1) (j := k) (by rwa [len,hn])
    exact ⟨_,he⟩
  | true =>
    simp only [Block.laneEffect,hw,↓reduceIte,mapM_head] at h
    obtain ⟨src,xs,rfl,hn,⟨hb,_⟩,hxs⟩ := h
    obtain ⟨vs,hxs⟩ := Option.isSome_iff_exists.mp hxs
    change xs.length = a.n at hn
    change ((tape t).st n).val (ℓ.env d t.1 t.2) src = some addr at hb
    obtain ⟨mt,step⟩ := ht
    obtain ⟨rfl,-⟩ := tc_store_step hb mod (by rwa [hn] : a.col + xs.length ≤ 512) hxs step live
    have len := (mapM_getElem? hxs).1
    refine ⟨by simp [a,LaneOp.issue,hw],_,rfl,by rw [fragment_length,len,hn],?_⟩
    intro k hk
    change a.op.write = true at hw
    rw [hw]
    obtain ⟨v,-,he⟩ := fragment_has (xs := vs) (c := t.1) (t := t.2) (a := a.col)
      (op := fun v => .write .weak (v%2^32)) (j := k) (by rwa [len,hn])
    exact ⟨_,he⟩

theorem Trace.mark_record (T : Trace w f tape) (live : ((tape t).st (n+1)).fault = false)
    (hi : (runs t)[n]? = some r) (home : t.1 = w.home) (hm : Mark w f t p m)
    (hp : f.pos t n = p) : m.record ℓ d t p r := by
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have hv := (tape t).step hi
  exact m.record_step ((T.pc home lt).symm.trans (congrArg Point.pc hp)) hv.fault
    ((T.mark home hm).2 lt hp) hv live

end Lachesis.FA4Clc.Proof.Matrix
