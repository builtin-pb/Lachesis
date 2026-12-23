import Proofs.Kit.Barriers.Continue.Packed
import Proofs.Kit.Copy

/-!
# Global writes through allocations, including clipped tensor outputs

Every byte written is identified by the allocation and its offset.
The proof of the group copy is the common part of StoreBox. It
takes the actual box and map, with no assumption that a coordinate
within it survives clipping at the tensor boundary.
-/

namespace Lachesis.Flow.Barriers.Tiles

open Front

variable {ℓ : KLaunch} {d : KDecoded} {x : Var} {s : State}
    {c t addr n sh : Nat} {a src dst : Src Nat} {cs : List (Src Nat)}
    {m : Tmap} {parts : List Int} {ps : List (Option Nat × Nat)}

def HeapOnly (d : KDecoded) := d.V.vars.filter (·.space == .global) = []

theorem HeapOnly.address (ok : HeapOnly d) (k j : Nat) :
    (ℓ.env d c t).locate (.sp .global) k j = ℓ.allocLoc k j := by
  change ℓ.locate d c t (.sp .global) k j = _
  simp only [KLaunch.locate, Vars.locateIn,KDecoded.vars_locate d _ (show Space.global ≠ .shared by decide)]
  simp [Vars.locate,show d.V.vars.filter (·.space == .global) = [] from ok]

theorem scalar (ok : HeapOnly d) (align : n % 4 = 0)
    (room : ∀ j < 4, (ℓ.allocLoc 1 (n+j)).isSome)
    (target : s.val (ℓ.env d c t) a = some n) (given : (s.val (ℓ.env d c t) src).isSome) :
    let op := Instr.st .weak (.sp .global) 4 a [src]
    Can (ℓ.env d c t) s op ∧ ∀ r u, Took (ℓ.env d c t) s op r u →
    ∃ ls v, r = ⟨[[.acc ⟨ls,.write .weak v⟩]],[]⟩ ∧
      ∀ l ∈ ls, ∃ j < 4, ℓ.allocLoc 1 (n+j) = some l := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp given
  have same : ℓ.allocLoc 4 n = ℓ.allocLoc 1 n := by
    unfold KLaunch.allocLoc
    simp only [align,Nat.mod_one,ite_true]
  have hb : (ℓ.allocLoc 1 n).isSome := by simpa using room 0 (by decide)
  obtain ⟨ls,h⟩ := Option.isSome_iff_exists.mp (mapM_isSome
    (l := List.range 4) (f := fun j => ℓ.allocLoc 1 (n+j)) (fun j hj => room j (List.mem_range.mp hj)))
  have bytes : (ℓ.env d c t).bytes (.sp .global) 4 4 n = some ls := by
    simp only [Env.bytes,ok.address,same,hb,guard,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,h]
  intro op
  have step : Instr.step (ℓ.env d c t) s op () =
      some (⟨[[.acc ⟨ls,.write .weak (v % 2 ^ 32)⟩]], []⟩, s.adv) := by
    simp [op,Instr.step,target,Env.elems_one,bytes,hv,Option.pure_def]
  refine ⟨⟨(),_,_,step⟩,?_⟩
  rintro r u ⟨⟨⟩,hs⟩
  rw [step] at hs
  refine ⟨ls,_,(Prod.mk.inj (Option.some.inj hs)).1.symm,?_⟩
  intro l mem
  obtain ⟨j,hj,atJ⟩ := mapM_mem h l mem
  exact ⟨j,List.mem_range.mp hj,atJ⟩

def Shipped (ℓ : KLaunch) (d : KDecoded) (x : Var) (c t sh n : Nat) (ps : List (Option Nat × Nat)) (r : StepOut Loc) :=
  ∃ ls ld v, r = ⟨[[.issue .bulkGroup]],[[⟨ls,.read .weak (.feed .src) v⟩,⟨ld,.copy 0⟩]]⟩ ∧
    (∀ l ∈ ls, ∃ b < n, (∃ a, (some a,sh+b) ∈ ps) ∧ l = .byte x.name (some (c,none)) (sh+b-x.base)) ∧
    (∀ l ∈ ld, ∃ a z, (some a,z) ∈ ps ∧ ℓ.allocLoc 1 a = some l) ∧
    (ps.filterMap fun p => p.1.map fun _ => p.2).mapM
      ((ℓ.env d c t).locate (.sp .shared) 1) = some ls ∧
    (ps.filterMap Prod.fst).mapM (ℓ.allocLoc 1) = some ld

theorem store (ok : HeapOnly d) (shared : Footprints.Holds x d ℓ) (fit : fits x sh n)
    (good : (ℓ.allocLoc 16 m.base).isSome) (lookup : ℓ.maps.lookup addr = some m) (tiled : m.im2col = none)
    (pad : m.pad = 0)
    (valid : ∀ i ∈ parts, 0 ≤ i) (ends : m.endsWhole (parts.headD 0))
    (box : m.bytes parts sh = some ps) (perm : (ps.map Prod.snd).Perm ((List.range n).map (sh + ·)))
    (room : ∀ a z, (some a,z) ∈ ps → (ℓ.allocLoc 1 a).isSome)
    (h₀ : s.val (ℓ.env d c t) src = some sh) (h₁ : s.val (ℓ.env d c t) dst = some addr)
    (h₂ : cs.mapM (fun a => (s.val (ℓ.env d c t) a).map (toInt 32)) = some parts) :
    let op := Instr.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false
    Can (ℓ.env d c t) s op ∧ ∀ r u, Took (ℓ.env d c t) s op r u → Shipped ℓ d x c t sh n ps r := by
  have hm : (ℓ.env d c t).tmap addr = some m := lookup
  rw [List.headD_eq_head?_getD] at ends
  have atS := base (c := c) (t := t) shared fit
  let cp := ps.filterMap fun (g,a) => g.map (some a,·)
  have copies : (ℓ.env d c t).copies s (.sp .global) (.sp .shared) addr sh (some m) (.tile [cs]) = some cp := by
    simp [Env.copies_tile,h₂,ok.address,good,Tmap.align,tiled,atS,pad,ends,ite_eq_left valid,box,cp,guard]
  have pair : ∀ p ∈ cp, ∃ b a, p = (some b,a) ∧ (some a,b) ∈ ps := by
    intro p hp
    obtain ⟨⟨g,b⟩,hg,eq⟩ := List.mem_filterMap.mp hp
    cases g with
    | none => simp at eq
    | some a => exact ⟨b,a,(Option.some.inj eq).symm,hg⟩
  have all : ∀ p ∈ cp, p.1.isSome := by
    intro p hp
    obtain ⟨_,_,rfl,_⟩ := pair p hp
    rfl
  have partition : cp.partition (·.1.isSome) = (cp,[]) := by
    have no : cp.filter (not ∘ (·.1.isSome)) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by simp [all p hp]
    rw [List.partition_eq_filter_filter,List.filter_eq_self.mpr all,no]
  have source : ∀ a ∈ cp.filterMap (·.1), ∃ j < n, (∃ v, (some v,sh+j) ∈ ps) ∧
      (ℓ.env d c t).locate (.sp .shared) 1 a = some (.byte x.name (some (c,none)) (sh+j-x.base)) := by
    intro a h
    obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp h
    obtain ⟨b,v,rfl,hb⟩ := pair p hp
    obtain rfl : b = a := Option.some.inj eq
    obtain ⟨j,hj,e⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem hb))
    have inBox := List.mem_range.mp hj
    change sh+j = b at e
    subst b
    simp only [fits,Footprints.fits,Bool.and_eq_true,decide_eq_true_eq] at fit
    exact ⟨j,inBox,⟨_,hb⟩,Footprints.locate shared (.inl rfl) (by omega) (by omega) (by omega)
      (Nat.mod_one _) (Nat.mod_one _)⟩
  obtain ⟨ls,hls⟩ := Option.isSome_iff_exists.mp
    (mapM_isSome (f := (ℓ.env d c t).locate (.sp .shared) 1) (l := cp.filterMap (·.1)) fun a ha => by
      obtain ⟨_,_,_,e⟩ := source a ha
      simp [e])
  obtain ⟨ld,hld⟩ := Option.isSome_iff_exists.mp
    (mapM_isSome (f := fun p => (ℓ.env d c t).locate (.sp .global) 1 p.2) (l := cp) fun p hp => by
      obtain ⟨b,a,rfl,hit⟩ := pair p hp
      rw [ok.address]
      exact room _ _ hit)
  obtain ⟨_,hcs⟩ := Option.isSome_iff_exists.mp (mapM_isSome_of_map h₂)
  intro op
  have step (v w : Val) : Instr.step (ℓ.env d c t) s op (none,[(v,w)]) =
      some (⟨[[.issue .bulkGroup]],[[⟨ls,.read .weak (.feed .src) v⟩,⟨ld,.copy 0⟩]]⟩,s.adv) := by
    simp [-List.partition_eq_filter_filter,op,Instr.step,Env.dests,h₀,h₁,hm,hcs,copies,partition,hls,hld,guard]
  refine ⟨⟨(none,[(.num 0,.num 0)]),_,_,step _ _⟩,?_⟩
  rintro r u ⟨⟨vm,vs⟩,exec⟩
  obtain rfl : vm = none := by
    cases vm
    · rfl
    simp [op,Instr.step,h₀,h₁,hm,guard] at exec
  have len : vs.length = 1 := by
    by_contra bad
    simp [op,Instr.step,Env.dests,h₀,h₁,guard,bad] at exec
  obtain ⟨⟨v,w⟩,rfl⟩ := List.length_eq_one_iff.mp len
  rw [step] at exec
  have srcs : (ps.filterMap fun p => p.1.map fun _ => p.2).mapM
      ((ℓ.env d c t).locate (.sp .shared) 1) = some ls := by
    rw [← storePairs_src]
    exact hls
  have dsts : (ps.filterMap Prod.fst).mapM (ℓ.allocLoc 1) = some ld := by
    rw [← storePairs_dst]
    simpa only [ok.address] using hld
  refine ⟨ls,ld,v,(Prod.mk.inj (Option.some.inj exec)).1.symm,?_,?_,srcs,dsts⟩
  · intro l hl
    obtain ⟨a,ha,eq⟩ := mapM_mem hls l hl
    obtain ⟨j,hj,hz,hit⟩ := source a ha
    exact ⟨j,hj,hz,Option.some.inj (eq.symm.trans hit)⟩
  intro l hl
  obtain ⟨p,hp,eq⟩ := mapM_mem hld l hl
  obtain ⟨b,a,rfl,hit⟩ := pair p hp
  exact ⟨a,b,hit,(ok.address 1 a).symm.trans eq⟩

end Lachesis.Flow.Barriers.Tiles
