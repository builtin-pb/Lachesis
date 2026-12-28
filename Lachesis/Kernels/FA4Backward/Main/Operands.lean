import Kernels.FA4Backward.Main.Descriptors
import Kernels.FA4Backward.Main.AllocSpan
import Proofs.Kit.Matrix.Operands

/-! # Which rank supplies each argument of a paired MMA

The even CTA issues. For each of the two units, A comes from the
unit's own rank and B comes from both ranks. B is cut at column 64.
The results keep the same row order in the arithmetic and in the
footprint, including the split lanes of the dQ output.
-/

namespace Lachesis.Backward.Main
open Front Setup
open FA4Causal (sm spot spot2 mapM_flat descK nudge)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {S : Launches} {t : S.Thread} {h m n r o z y : Nat}

/-! ## The pair in the five-launch program -/

private theorem locate (t : S.Thread) (w : Win) (a : Nat) :
    (S.prog.env t).locate w 1 a =
      (((job t).ℓ.env (job t).d (block t) (tid t)).locate w 1 a).map
        (fun l => (some t.1.val,l)) := by
  obtain ⟨k,c,j⟩ := t
  simp only [Launches.prog]
  split <;> rfl

private theorem mapa (t : S.Thread) :
    (S.prog.env t).mapa = mapaOf (PTX.vol (job t).ℓ.cluster) := by
  obtain ⟨k,c,j⟩ := t
  simp only [Launches.prog]
  split <;> rfl

private theorem pair_map (t : S.Thread) :
    (S.prog.env t).pair =
      ((job t).ℓ.env (job t).d (block t) (tid t)).pair.map fun p =>
        ⟨fun (o,l) => if o = some t.1.val then (p.peer l).map (fun v => (some t.1.val,v))
          else none, (some t.1.val,p.hand)⟩ := by
  obtain ⟨k,c,j⟩ := t
  simp only [Launches.prog]
  split <;> rfl

private theorem peer (D : Setup S) (ht : t.1.val = 1) (he : block t%2 = 0) :
    ∃ p, (S.prog.env t).pair = some p ∧ ∀ r n,
      p.peer (some t.1.val,.cell (block t) r n) =
        some (some t.1.val,.cell (block t+1) r n) := by
  have paired : (job t).d.paired = true := by rw [D.main t ht,D.entries.2.1]; rfl
  have eq : ((job t).ℓ.env (job t).d (block t) (tid t)).pair =
      some (pairOf (job t).ℓ.clusters (block t)) := by
    change (if (job t).d.paired then _ else _) = _
    rw [paired]; rfl
  rw [pair_map,eq,Option.map_some,D.main t ht]
  refine ⟨_,rfl,fun r n => ?_⟩
  simp [pairOf,D.main_peer,he]


/-- A pair side carries addresses and cell names to the same CTA. -/
structure AtRank (t : S.Thread) (h : Nat) (s : Side Place) : Prop where
  byte : ∀ o < 231424, ((s.sh (1024+o)).bind fun p => (S.prog.env t).locate p.1 1 p.2) =
    some (some t.1.val,sm (block t+h) o)
  cell : ∀ r n, s.tm (some t.1.val,.cell (block t) r n) =
    some (some t.1.val,.cell (block t+h) r n)

theorem sides (D : Setup S) (ht : t.1.val = 1) (he : block t%2 = 0) :
    (S.prog.env t).window = 0 ∧
    ∃ s : Nat → Side Place, (S.prog.env t).sides = some [s 0,s 1] ∧
      ∀ h < 2, AtRank t h (s h) := by
  have hw : (S.prog.env t).window = 0 := by
    rw [window,D.main t ht,D.main_rank,he,Nat.zero_mul]
  have hm : (S.prog.env t).mapa = mapaOf 2 := by
    rw [mapa,D.main t ht,D.inv.main.shape.2.2.1]; rfl
  have hr : (S.prog.env t).rank 0 = some 0 := by
    rw [Env.rank,hm]; rfl
  obtain ⟨p,hp,hpeer⟩ := peer D ht he
  have hs : (S.prog.env t).side = 0 := by
    rw [Env.side,hp,hw,hr]; rfl
  let s : Nat → Side Place := fun j =>
    ⟨fun a => ((S.prog.env t).mapa a (route true 0 j)).map (.cluster,·),
     if j == 0 then some else p.peer⟩
  refine ⟨hw,s,?_,fun j hj => ⟨fun o ho => ?_,fun r n => ?_⟩⟩
  · simp only [Env.sides,hp,hw,hr,hs,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rfl
  · have route_j : route true 0 j = j := by simp [route,Nat.mod_eq_of_lt hj]
    have hl : 1024+o < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
    have active : Active D t := ⟨ht⟩
    have key := active.cluster_byte hj ho (Nat.mod_one _) rfl
    rw [he,Nat.sub_zero,Nat.add_assoc _ 1024 o] at key
    simpa only [ht,s,hm,route_j,mapaOf,Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl,hj,
      show 0 < 2 by decide,and_self,↓reduceIte,Option.map_some,Option.bind_some] using key
  · interval_cases j
    · rfl
    · exact hpeer r n

/-! ## The shared footprints -/

/-- Shared operand on side `s`, from the even issuer's window zero. -/
def sharedRead (e : Env Reg Place) (s : Side Place) (k : MmaKind)
    (word : Nat) (tr : Bool) (m : Nat) : Option (List Place) :=
  (Desc.of word).bind fun dc =>
    (dc.offsets k tr m).mapM fun a => (s.sh a).bind fun p => e.locate p.1 1 p.2

def sharedFp (t : S.Thread) (h m : Nat) (g : Nat → Nat → Nat → Nat) : List Place :=
  (List.range m).flatMap fun r => (List.range 16).flatMap fun z =>
    (List.range 2).map fun y => (some t.1.val,sm (block t+h) (g r z y))

variable {s : Side Place} {g : Nat → Nat → Nat → Nat}

theorem Mapped.read {word base bytes : Nat} {tr : Bool}
    (map : Mapped word tr m base bytes g) (hs : AtRank t h s) :
    sharedRead (S.prog.env t) s .f16 word tr m = some (sharedFp t h m g) := by
  obtain ⟨dc,decode,limit,atByte⟩ := map
  rw [sharedRead,decode,Option.bind_some]
  unfold Desc.offsets sharedFp
  refine mapM_flat fun r hr z hz y hy => ?_
  rw [List.mem_range] at hr hz hy
  obtain ⟨e,_,bound⟩ := atByte r hr z hz y hy
  change ((s.sh (dc.address tr 2 r z + y)).bind fun p =>
    (S.prog.env t).locate p.1 1 p.2) = _
  rw [e]
  exact hs.byte _ (by omega)

theorem sharedFp_get (hr : r < m) (hz : z < 16) (hy : y < 2) :
    (sharedFp t h m g)[2*(16*r+z)+y]? = some (some t.1.val,sm (block t+h) (g r z y)) := by
  rw [sharedFp,show 2*(16*r+z)+y = 32*r+(2*z+y) by omega,List.flatMap_def,
      flatten_getElem? (n := 32)
        (fun _ hu => by rcases List.mem_map.mp hu with ⟨_,_,rfl⟩; simp [List.length_flatMap])
        (by omega : 2*z+y < 32),
      List.getElem?_map,List.getElem?_range hr,Option.map_some,Option.bind_some,
      List.flatMap_def,flatten_getElem? (n := 2)
        (fun _ hu => by rcases List.mem_map.mp hu with ⟨_,_,rfl⟩; simp) hy,
      List.getElem?_map,List.getElem?_range hz,Option.map_some,Option.bind_some,
      List.getElem?_map,List.getElem?_range hy]
  rfl

theorem mem_sharedFp {l : Place} :
    l ∈ sharedFp t h m g ↔ ∃ r < m, ∃ z < 16, ∃ y < 2,
      (some t.1.val,sm (block t+h) (g r z y)) = l := by
  simp only [sharedFp,List.mem_flatMap,List.mem_map,List.mem_range]

/-! ## Tensor Memory and the unmasked cell list -/

variable {x : Mma} {i a : Nat}

private theorem tmem_at (t : S.Thread) (hr : r < 128) (hn : a+n < 512) :
    (S.prog.env t).locate (.sp .tmem) 1 (tmemAt a r n) =
      some (some t.1.val,.cell (block t) r (a+n)) := by
  have e := locate_tmemAt (job t).ℓ (job t).d (block t) (tid t)
    (off := 0) (row := r) (by omega) hn
  simp only [Nat.mul_zero,Nat.zero_add] at e
  rw [locate,e]; rfl

/-- A of dK and dV. One instruction consumes eight cells of packed
H or P per lane, starting at column `a`. -/
def packedFp (t : S.Thread) (h a : Nat) : List Place :=
  (rectangle (block t+h) a 128 8).map (some t.1.val,·)

theorem AtRank.packed (hs : AtRank t h s) (ha : a = 0 ∨ a = 256) (hi : i < 8) :
    (((S.prog.env t).span (tmemAt a 0 (8*i)) 128 8).bind fun xs => xs.mapM s.tm) =
      some (packedFp t h (a+8*i)) := by
  let ps := (List.range 128).flatMap fun r => (List.range 8).map fun n => (r,n)
  have words (j : Nat) : packedFp t j (a+8*i) =
      ps.map fun p => (some t.1.val,Loc.cell (block t+j) p.1 (a+8*i+p.2)) := by
    simp only [ps,packedFp,rectangle,List.map_flatMap,List.map_map]; rfl
  have span : (S.prog.env t).span (tmemAt a 0 (8*i)) 128 8 = some (packedFp t 0 (a+8*i)) := by
    rw [show tmemAt a 0 (8*i) = a+8*i by unfold tmemAt; omega, launch_span,
        locate_span _ _ _ _ le_rfl (by omega)]
    rfl
  rw [span,Option.bind_some,words,words,List.mapM_map]
  exact mapM_some fun p _ => hs.cell p.1 (a+8*i+p.2)

theorem packedFp_get (hr : r < 128) (hz : z < 16) :
    (packedFp t h (a+8*i))[8*r+z/2]? =
      some (some t.1.val,.cell (block t+h) r (a+(16*i+z)/2)) := by
  rw [packedFp,List.getElem?_map,rectangle,List.flatMap_def,
      flatten_getElem? (n := 8)
        (fun _ hu => by rcases List.mem_map.mp hu with ⟨_,_,rfl⟩; simp)
        (by omega : z/2 < 8),
      List.getElem?_map,List.getElem?_range hr,Option.map_some,Option.bind_some,
      List.getElem?_map,List.getElem?_range (by omega : z/2 < 8),
      show a+(16*i+z)/2 = a+8*i+z/2 by omega]
  rfl

/-- Common layout facts, independent of operand values and the
accumulation predicate. The first alternative is exclusive to dQ. -/
structure PairedLayout (x : Mma) : Prop where
  kind : x.kind = .f16
  scale : x.scales = none
  cols : x.n = 128
  form : (x.m = 128 ∧ x.aTmem = false ∧ x.d = 64 ∧ x.masks = List.replicate 8 0) ∨
         (x.m = 256 ∧ x.d+128 ≤ 512 ∧ x.masks = [])

def outFp (t : S.Thread) (h : Nat) (x : Mma) : List Place :=
  (x.cells 2 h).map fun p =>
    let dest := x.dAt p.1 p.2 2
    (some t.1.val,.cell (block t+h) dest.1 (x.d+dest.2))

namespace PairedLayout
variable (e : PairedLayout x)
include e

theorem narrow (hm : x.m = 128) (r n : Nat) :
    x.dAt r n 2 = (r+64*(n/64),n%64) := by
  simp [Mma.dAt,Mma.splitD,hm,e.cols]

theorem wide (hm : x.m = 256) (r n : Nat) :
    x.dAt r n 2 = (r,n) := by
  simp [Mma.dAt,Mma.splitD,Mma.dRow,hm,e.kind]

theorem row (r n : Nat) : x.aRow r n 2 = r := by
  rcases e.form with ⟨_,h,_⟩ | ⟨hm,_⟩
  · simp [Mma.aRow,h]
  · simp [Mma.aRow,e.wide hm]

theorem inside (hr : r < x.m/2) (hn : n < 128) :
    (x.dAt r n 2).1 < 128 ∧ x.d+(x.dAt r n 2).2 < 512 := by
  rcases e.form with ⟨hm,_,hd,_⟩ | ⟨hm,hd,_⟩
  · rw [e.narrow hm]; dsimp only; omega
  · rw [e.wide hm]; dsimp only; omega

theorem cells (h : Nat) : x.cells 2 h =
    (List.range (x.m/2)).flatMap fun r => (List.range 128).map (r,·) := by
  rcases e.form with ⟨_,_,_,hm⟩ | ⟨_,_,hm⟩
  · have zero (n : Nat) : (List.replicate 8 0 : List Nat).getD n 0 = 0 := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_replicate]
      split <;> rfl
    have on (l : Nat) : x.on h l = true := by
      unfold Mma.on
      rw [hm,zero,Nat.zero_testBit]; rfl
    simp only [Mma.cells,on,List.filter_true,e.cols]
  · rw [Mma.cells_of_masks hm,e.cols]

theorem get (h : Nat) (hr : r < x.m/2) (hn : n < 128) :
    (x.cells 2 h)[128*r+n]? = some (r,n) := by
  rw [e.cells,List.flatMap_def,flatten_getElem? (n := 128)
    (fun _ hu => by rcases List.mem_map.mp hu with ⟨_,_,rfl⟩; simp) hn]
  simp [List.getElem?_range hr,List.getElem?_range hn]

theorem out_get (t : S.Thread) (h : Nat) (hr : r < x.m/2) (hn : n < 128) :
    (outFp t h x)[128*r+n]? =
      some (some t.1.val,.cell (block t+h) (x.dAt r n 2).1 (x.d+(x.dAt r n 2).2)) := by
  rw [outFp,List.getElem?_map,e.get h hr hn]; rfl

theorem nonempty (t : S.Thread) (h : Nat) : (outFp t h x).isEmpty = false := by
  have pos : 0 < x.m/2 := by rcases e.form with ⟨hm,_⟩ | ⟨hm,_⟩ <;> omega
  rw [List.isEmpty_eq_false_iff]
  exact List.ne_nil_of_mem (List.mem_of_getElem? (e.out_get t h pos (by decide : 0 < 128)))

theorem destinations (hs : AtRank t h s) :
    (S.prog.env t).mmaCells x s.tm 2 h = some (outFp t h x) := by
  unfold Env.mmaCells outFp
  refine mapM_some fun p hp => ?_
  obtain ⟨r,n⟩ := p
  obtain ⟨hr,hn,_⟩ := Mma.mem_cells.mp hp
  rw [e.cols] at hn
  obtain ⟨lane,col⟩ := e.inside hr hn
  change (((S.prog.env t).locate (.sp .tmem) 1
    (tmemAt x.d (x.dAt r n 2).1 (x.dAt r n 2).2)).bind s.tm) = _
  rw [tmem_at t lane col,Option.bind_some,hs.cell]

end PairedLayout

/-! ## Read order -/

/-- The B matrix is always shared. The two ranks supply its halves
in order, independent of which of the two units is reading. -/
theorem PairedLayout.reads {sides : Nat → Side Place} {A : List Place} {base bytes : Nat}
    (e : PairedLayout x) (hw : (S.prog.env t).window = 0)
    (hs : ∀ j < 2, AtRank t j (sides j)) (hh : h < 2)
    (hA : if x.aTmem then
        (((S.prog.env t).span x.a 128 8).bind fun xs => xs.mapM (sides h).tm) = some A
      else sharedRead (S.prog.env t) (sides h) .f16 x.a x.transA (x.m/2) = some A)
    (hB : Mapped x.b x.transB 64 base bytes g) :
    (S.prog.env t).mmaReads x [sides 0,sides 1] h =
      some ((A,if x.aTmem then .tmem else .src) ::
        (sharedFp t 0 64 g,.src) :: (sharedFp t 1 64 g,.src) ::
        (if x.accumulate then [(outFp t h x,.acc)] else [])) := by
  have hj : [sides 0,sides 1][h]? = some (sides h) := by interval_cases h <;> rfl
  have left := hB.read (hs 0 (by decide))
  have right := hB.read (hs 1 (by decide))
  have dest := e.destinations (hs h hh)
  have full : MmaKind.f16.block = none := rfl
  unfold sharedRead Desc.offsets at hA left right
  cases ha : x.aTmem with
  | false =>
    rw [ha,ite_eq_right (by decide : ¬ false = true)] at hA
    simp only [Env.mmaReads,hj,ha,e.kind,e.cols,e.scale,hw,MmaKind.filled full,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd,
      show 128 / 2 = 64 from rfl,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
      Option.bind_some,Option.map_some,Option.pure_def,Bool.false_eq_true,↓reduceIte,
      hA,left,right,dest,e.nonempty]
    cases x.accumulate <;> rfl
  | true =>
    rw [ha,ite_eq_left rfl] at hA
    -- Only the 256-row form uses A in Tensor Memory. Each rank reads a full 128-row panel.
    have hm : x.m = 256 := (e.form.resolve_left (fun h => Bool.noConfusion (h.2.1.symm.trans ha))).1
    have lanes : (if x.splitD 2 then List.range tmemLanes else
        (List.range (x.m/2)).map x.dRow) = List.range tmemLanes := by
      have row : x.dRow = ({x with m := 128} : Mma).dRow := by
        funext r
        simp [Mma.dRow, hm]
      rw [row, Mma.splitD, hm]
      exact lanes_all (x := {x with m := 128}) rfl
    have readA : ((((List.range tmemLanes).flatMap fun r => (List.range 8).map (tmemAt x.a r)).mapM
        ((S.prog.env t).locate (.sp .tmem) 1)).bind fun xs => xs.mapM (sides h).tm) = some A := hA
    simp only [Env.mmaReads,hj,ha,e.kind,e.cols,e.scale,hw,MmaKind.filled full,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd,
      show 128 / 2 = 64 from rfl,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
      Option.bind_some,Option.map_some,Option.pure_def,Bool.false_eq_true,↓reduceIte,
      lanes,readA,left,right,dest,e.nonempty]
    cases x.accumulate <;> rfl

/-! ## Cuts from the packed answers -/

private theorem parts {v : Val} {k : Nat} {f : Nat → Nat} (hk : k = 16)
    (hv : ∀ z < 16, v.part 16 (16*r+z) = some (f z)) :
    ∃ w, v.part (k*16) r = some w ∧
      (⟨(List.range k).map fun z => bits w (16*z) 16, Numerics.operand_length⟩ :
        {xs : List Nat // xs.length = k}) =
      ⟨(List.range k).map f,Numerics.operand_length⟩ := by
  subst k
  have first := hv 0 (by decide)
  cases v <;> try contradiction
  refine ⟨_,rfl,Subtype.ext (List.map_congr_left fun z hz => ?_)⟩
  rw [List.mem_range] at hz
  have item := hv z hz
  simp only [Val.part,bits,Option.some.injEq] at item ⊢
  rw [bits_mod _ _ _ _ (by omega),Nat.div_div_eq_div_mul,← pow_add,
      show 16*16*r+16*z = 16*(16*r+z) by omega]
  exact item

/-- In particular dQ uses the same 64 A rows for both feature halves.
A and B are cut into sixteen bf16 values in increasing term order. No
finiteness is assumed, and an undefined arithmetic result stays none. -/
theorem PairedLayout.outs (e : PairedLayout x) (hr : r < x.m/2) (hn : n < 128)
    {f : List Nat → List Nat → (a b : {xs : List Nat // xs.length = x.kind.k}) → Nat → Option Nat}
    {vs : List Val} {A B : Val} {u v : Nat → Nat} {c : Nat}
    (ha : vs[0]? = some A) (hb : vs[1+n/64]? = some B)
    (hu : ∀ z < 16, A.part 16 (16*r+z) = some (u z))
    (hv : ∀ z < 16, B.part 16 (16*(n%64)+z) = some (v z))
    (hc : (if x.accumulate then vs[3]?.bind (·.part 32 (128*r+n)) else some 0) = some c) :
    (x.outs f vs 2 h)[128*r+n]? =
      some (f [] [] ⟨(List.range x.kind.k).map u,Numerics.operand_length⟩
        ⟨(List.range x.kind.k).map v,Numerics.operand_length⟩ c) := by
  have hk : x.kind.k = 16 := by rw [e.kind]; rfl
  have hw (a : Nat) : x.kind.width a = 16 := by
    rw [e.kind,MmaKind.width_unscaled (k := .f16) rfl]; rfl
  obtain ⟨a,pa,ea⟩ := parts hk hu
  obtain ⟨b,pb,eb⟩ := parts hk hv
  unfold Mma.outs
  simp only [List.getElem?_map,List.getElem?_zipIdx,e.get h hr hn,
    Option.map_some,Nat.zero_add,e.cols,show 128 / 2 = 64 from rfl,e.row,hw,
    ha,hb,Option.bind_eq_bind,Option.bind_some,pa,pb]
  rw [ea,eb]
  cases ac : x.accumulate with
  | false =>
    rw [ac,ite_eq_right (by decide : ¬ false = true)] at hc
    cases hc
    rw [e.scale]; rfl
  | true =>
    rw [ac,ite_eq_left rfl] at hc
    obtain ⟨V,h1,h2⟩ := Option.bind_eq_some_iff.mp hc
    simp only [↓reduceIte,show 1+2 = 3 from rfl,h1,Option.bind_some,h2,e.scale]

/-! ## The actual products -/

def dqMma (q i : Nat) (acc : Bool) : Mma :=
  { toIDesc := ⟨1,1,1,true,true,128,128,false⟩, kind := .f16, aTmem := false,
    d := 64, a := dqWord 181248 q i, b := dqWord 148480 q i, accumulate := acc,
    masks := List.replicate 8 0 }

def scoreMma (a b d i : Nat) : Mma :=
  { toIDesc := ⟨1,1,1,false,false,128,256,false⟩, kind := .f16, aTmem := false,
    d, a := stepWord (descK a) (nudge i) i, b := stepWord (descK b) (scoreBDelta i) i,
    accumulate := i != 0, masks := [] }

def kvMma (a o i : Nat) (acc : Bool) : Mma :=
  { toIDesc := ⟨1,1,1,false,true,128,256,false⟩, kind := .f16, aTmem := true,
    d := a+128, a := tmemAt a 0 (8*i), b := stepWord ((1024+o)/16) (128*i) i,
    accumulate := acc, masks := [] }

section
variable {pair : Nat → Side Place} {q b d : Nat}
    (hw : (S.prog.env t).window = 0) (hs : ∀ j < 2, AtRank t j (pair j))
    (hh : h < 2) (hi : i < 8)
include hw hs hh hi

/-- Row 64·h+r of the packed query and feature n use H in rank h
and K in rank n/64. Both are taken at key 128·q+16·i+z. -/
theorem dq_reads (hq : q < 2) (acc : Bool) :
    let x := dqMma q i acc
    let hTile := fun r z y => 181248 + spot (128*q+16*i+z) r y
    let kTile := fun r z y => 148480 + spot (128*q+16*i+z) r y
    x.ok 2 = true ∧ PairedLayout x ∧
    (S.prog.env t).mmaReads x [pair 0,pair 1] h =
      some ((sharedFp t h 64 hTile,.src) :: (sharedFp t 0 64 kTile,.src) ::
        (sharedFp t 1 64 kTile,.src) :: (if acc then [(outFp t h x,.acc)] else [])) := by
  intro x hTile kTile
  have ok := dq_accepted x.a x.b
  rw [idesc_dq,Option.map_some] at ok
  have e : PairedLayout x := ⟨rfl,rfl,rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  refine ⟨Option.some.inj ok,e,?_⟩
  have ha := (dq_bytes (o := 181248) (.inl rfl) hq hi).read (hs h hh)
  have hb := dq_bytes (o := 148480) (.inr rfl) hq hi
  have src : x.aTmem = false := rfl
  have step := e.reads (A := sharedFp t h 64 hTile) hw hs hh (by
    rw [src,ite_eq_right (by decide : ¬ false = true),show x.m = 128 from rfl,show 128 / 2 = 64 from rfl]
    exact ha) hb
  rw [src,ite_eq_right (by decide : ¬ false = true)] at step
  exact step

/-- K times Q and V times G. The rank split on B is by packed query. -/
theorem score_reads (ha : a = 17408 ∨ a = 50176) (hb : b = 1024 ∨ b = 115712)
    (hd : d = 0 ∨ d = 256) :
    let x := scoreMma a b d i
    let rows := fun r z y => spot2 a r (16*i+z) y
    let cols := fun r z y => b + 8192*((16*i+z)/64) + spot r ((16*i+z)%64) y
    x.ok 2 = true ∧ PairedLayout x ∧
    (S.prog.env t).mmaReads x [pair 0,pair 1] h =
      some ((sharedFp t h 128 rows,.src) :: (sharedFp t 0 64 cols,.src) ::
        (sharedFp t 1 64 cols,.src) :: (if x.accumulate then [(outFp t h x,.acc)] else [])) := by
  intro x rows cols
  have ok : x.ok 2 = true := by
    simp only [x,scoreMma,Mma.ok,Mma.splitD,MmaKind.block,Bool.not_false,Bool.true_or]
    rcases hd with rfl | rfl <;> decide +kernel
  have e : PairedLayout x := ⟨rfl,rfl,rfl,.inr ⟨rfl,show d+128 ≤ 512 by omega,rfl⟩⟩
  have src : x.aTmem = false := rfl
  have step := e.reads (A := sharedFp t h 128 rows) hw hs hh (by
    rw [src,ite_eq_right (by decide : ¬ false = true),show x.m = 256 from rfl,show 256 / 2 = 128 from rfl]
    exact (scoreA_bytes ha hi).read (hs h hh)) (scoreB_bytes hb hi)
  rw [src,ite_eq_right (by decide : ¬ false = true)] at step
  exact ⟨ok,e,step⟩

/-- dV and dK. The packed A is in the unit's rank and B is split by
feature, as in dQ. Both use packed query 16·i+z. -/
theorem kv_reads (ha : a = 0 ∨ a = 256) (ho : o = 82944 ∨ o = 99328) (acc : Bool) :
    let x := kvMma a o i acc
    let cols := fun r z y => o + spot (16*i+z) r y
    x.ok 2 = true ∧ PairedLayout x ∧
    (S.prog.env t).mmaReads x [pair 0,pair 1] h =
      some ((packedFp t h (a+8*i),.tmem) :: (sharedFp t 0 64 cols,.src) ::
        (sharedFp t 1 64 cols,.src) :: (if acc then [(outFp t h x,.acc)] else [])) := by
  intro x cols
  have ok : x.ok 2 = true := by
    simp only [x,kvMma,Mma.ok,Mma.splitD,MmaKind.block]
    rcases ha with rfl | rfl <;> interval_cases i <;> decide +kernel
  have e : PairedLayout x :=
    ⟨rfl,rfl,rfl,.inr ⟨rfl,show a+128+128 ≤ 512 by omega,rfl⟩⟩
  have src : x.aTmem = true := rfl
  have step := e.reads (A := packedFp t h (a+8*i)) hw hs hh (by
    rw [src,ite_eq_left rfl]
    exact (hs h hh).packed ha hi) (kv_bytes ho hi)
  rw [src,ite_eq_left rfl] at step
  exact ⟨ok,e,step⟩

end

/-- The B read selected by `PairedLayout.outs`, down to the byte
index inside its packed answer. -/
theorem b_byte {first : List Place × AsyncOperand} {rest : List (List Place × AsyncOperand)}
    (hn : n < 128) (hz : z < 16) (hy : y < 2) :
    let inputs := first :: (sharedFp t 0 64 g,.src) :: (sharedFp t 1 64 g,.src) :: rest
    (inputs[1+n/64]?).bind (fun p => p.1[2*(16*(n%64)+z)+y]?) =
      some (some t.1.val,sm (block t+n/64) (g (n%64) z y)) := by
  intro inputs
  have eq := sharedFp_get (t := t) (g := g) (h := n/64)
    (Nat.mod_lt n (by decide : 0 < 64)) hz hy
  rcases (show n/64 = 0 ∨ n/64 = 1 by omega) with half | half <;>
    rw [half] at eq ⊢ <;> exact eq

/-- Inverse of the dQ Tensor Memory layout, for a consumer taking
64 consecutive columns starting at column 64 in lane `l`. -/
theorem PairedLayout.split_get (e : PairedLayout x) (hm : x.m = 128) {l : Nat}
    (hl : l < 128) (hn : n < 64) :
    (outFp t h x)[128*(l%64)+(64*(l/64)+n)]? =
      some (some t.1.val,.cell (block t+h) l (64+n)) := by
  have hd : x.d = 64 := by
    rcases e.form with ⟨_,_,d,_⟩ | ⟨m,_⟩
    · exact d
    · omega
  rw [e.out_get t h (by omega : l%64 < x.m/2) (by omega : 64*(l/64)+n < 128),
    e.narrow hm,hd]
  dsimp only
  rw [show l%64+64*((64*(l/64)+n)/64) = l by omega,
      show (64*(l/64)+n)%64 = n by omega]

end Lachesis.Backward.Main
