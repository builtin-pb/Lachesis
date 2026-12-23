import Proofs.FA4.Output.Statement
import Proofs.FA4.Host
import Proofs.Kit.Value.Dot

/-!
# Launches for checking the output statement

Keep the four maps of `FA4.two` and their descriptors and use one tile of one head. The host supplies a
function on half-word offsets for the tensor data. All LSE rows occupy a disjoint
region of the allocation. Those bytes start at zero.
-/

namespace Lachesis.FA4

open Lachesis.Front

def two := launch (Host.packed 2 256 128 2 2)
def three := launch (Host.packed 3 512 256 1 3)
def third := launch (Host.packed 2 256 384 2 2)

/-- Three key blocks force a second iteration of each role's key loop. -/
theorem third_keyblocks : (arg third 1 0 4 + 127) / 128 = 3 ∧ (arg two 1 0 4 + 127) / 128 = 1 := by decide

theorem tiles_per_cta : (tiles two, two.grid.1, tiles three, three.grid.1, tiles third, third.grid.1) =
    (4, 2, 6, 3, 4, 2) := by decide

theorem contract_sat {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    Contract two d ∧ Contract three d ∧ Contract third d := by
  refine ⟨Host.Range.contract ?_ hd, Host.Range.contract ?_ hd, Host.Range.contract ?_ hd⟩
  all_goals
    constructor
    case descriptors => decide +kernel
    all_goals first | decide | simp [KLaunch.Written, KLaunch.Buffer, Front.Apart,
      launch, Host.packed, Host.view, Host.Row, Out.elemAddr, mapRows, Host.lseVector, tensor, sharedGeneric, localGeneric]
    all_goals (repeat' first | apply And.intro | intro) <;> omega

#print axioms contract_sat

end Lachesis.FA4

namespace Lachesis.FA4.Out.Sample

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open Lachesis.Front
open Lachesis.Float (f16 f32)

private def byte (data : Nat → Nat) (b : Nat) : Option (Fin 256) :=
  if b < 2^24 then
    some ⟨(data (b/2) / 256^(b%2)) % 256, Nat.mod_lt _ (by decide)⟩
  else some 0

def launch (sq sk c : Nat) (data : Nat → Nat) : KLaunch :=
  { two with
    args := [sq, sk, 0, 0, 2^25] ++ [5,6,7,8].map (two.args.getD · 0) ++
      [c, 0, 0, divider 1, 0, divider 1, 0, 1, 0]
    allocs := [⟨2^24, 2^35, byte data⟩] }

variable {sq sk c n i : Nat} {data : Nat → Nat} {d : KDecoded} {m : Tmap}

theorem loc {al : Nat} (ha : n % al = 0) (h : 2^24 ≤ n) (hu : n < 2^24 + 2^35) :
    (launch sq sk c data).allocLoc al n = some (.heap 0 (n - 2^24)) := by
  simp only [KLaunch.allocLoc, launch, ha, h, hu, List.zipIdx_cons, List.findSome?_cons, true_and, ↓reduceIte]

private theorem maps (hd : decodeKernelText text = .ok d) (hi : i ∈ [5,6,7,8])
    (hm : m ∈ mapAt (launch sq sk c data) d i) :
    2^24 ≤ m.base ∧ m.base + extent m ≤ 2^25 ∧ (m.span = 128 ∧ m.atom = 16) ∧ m.base % 2 = 0 ∧
      ∀ a ∈ m.axes, a.stride % 2 = 0 := by
  change m ∈ mapAt two d i at hm
  rw [two, Host.mapAt_launch hd _ hi, Option.mem_def, Option.some.injEq] at hm
  subst m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> decide

private theorem fits (hq : sq < 2^32) (hk : sk < 2^32) (hc : c < 2^32) :
    ∀ p ∈ (paramLayout.map Prod.snd).zip (launch sq sk c data).args, p.2 < 256 ^ p.1 := by
  have h : ∀ i ∈ [5,6,7,8], two.args.getD i 0 < 256 ^ 128 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl|rfl|rfl|rfl) <;> exact Nat.mod_lt _ (by decide)
  norm_num [paramLayout, launch, List.zip, divider, ceilLog2] at h ⊢
  omega

private theorem within (hp : (n, m) ∈ two.maps) :
    m.align = 16 ∧ m.base % 16 = 0 ∧ 2^24 ≤ m.base ∧ m.base < 2^24 + 2^35 := by
  simp only [two, FA4.launch, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

private theorem admitted (hd : decodeKernelText text = .ok d)
    (hq : sq < 2^32) (hk : sk < 2^32) (hc : c < 2^32) :
    (launch sq sk c data).Admits d := by
  obtain ⟨hg,hb,hlen,_,_,_,_,hp,hm,he⟩ := (contract_sat hd).1.admits
  have ht := params_of
  rw [hd] at ht
  simp only [Except.toOption, Option.map_some, Option.some.injEq] at ht
  refine ⟨hg,hb,hlen,?_,?_,?_,?_,hp,?_,he⟩
  · intro p a ha
    have hs := congrArg (List.map Prod.snd) ht
    have hz : (p.size, a) ∈ (d.params.map (·.size)).zip (launch sq sk c data).args := by
      rw [List.zip_map_left]
      exact List.mem_map_of_mem ha
    rw [List.map_map] at hs
    change d.params.map (·.size) = _ at hs
    rw [hs] at hz
    exact fits hq hk hc _ hz
  · intro A ha
    obtain rfl := List.mem_singleton.mp ha
    change 2^24 + 2^35 ≤ 2^64
    decide
  · intro k k' A B ha hb hne
    obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hl',_⟩ := List.getElem?_eq_some_iff.mp hb
    change k < 1 at hl
    change k' < 1 at hl'
    omega
  · intro A hA a b n _ hn
    obtain rfl := List.mem_singleton.mp hA
    change n < 2^24 + 2^35 at hn
    have h := no_globals
    rw [hd] at h
    simp only [Except.toOption, Option.map_some, Option.some.injEq] at h
    have hvars := h
    have hnil : (d.vars two.dyn).vars.filter (·.space == .global) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      simp only [KDecoded.vars, List.mem_map] at hv
      obtain ⟨x,hx,rfl⟩ := hv
      have := List.all_eq_true.mp hvars x hx
      split <;> simp_all only [bne_iff_ne, ne_eq, beq_iff_eq] <;> grind
    have hs : ¬sharedGeneric ≤ n := by unfold sharedGeneric; omega
    have hl : ¬localGeneric ≤ n := by unfold localGeneric; omega
    change (d.vars two.dyn).locateIn _ _ _ _ _ _ = _
    simp [Vars.locateIn_generic, hs, hl, Vars.locate, hnil]
  · intro p h
    obtain ⟨ok, ⟨q, n, hz, lo, hi, hr⟩, -⟩ := hm p h
    obtain ⟨al,ha,hl,hu⟩ := within (n := p.1) (m := p.2) h
    refine ⟨ok, ⟨q, n, ?_, lo, hi, hr⟩, by rw [al,loc ha hl hu]; rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨hq, hn⟩ := List.getElem?_zip_eq_some.mp hk
    have hs := congrArg (·[k]?) ht
    simp only [List.getElem?_map, hq, Option.map_some] at hs
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hs.symm
    change k < 18 at hk
    refine List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hq, ?_⟩)
    interval_cases k <;> simp only [paramLayout, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hs <;> first | omega | simp [launch, hn]

private theorem stocked (sq sk c : Nat) (data : Nat → Nat) (hn : n < 2^24) :
    (((launch sq sk c data).allocs[0]?).bind (·.init n)).isSome = true := by
  simp only [launch, List.getElem?_cons_zero, Option.bind_some, byte, hn, ↓reduceIte, Option.isSome_some]

theorem contract (hd : decodeKernelText text = .ok d)
    (hq : sq < 2^32) (hk : sk < 2^32) (hc : c < 2^32) :
    Contract (launch sq sk c data) d := by
  have h := (contract_sat hd).1
  have div (i : Nat) (hi : i = 12 ∨ i = 14) : Divider (launch sq sk c data) i := by
    exact (divider_of (ℓ := launch sq sk c data) (d := 1) (pad := 0) (i := i)
      (by rcases hi with rfl|rfl <;> rfl) (by decide) (by decide) (by decide)).2
  refine ⟨⟨admitted hd hq hk hc, rfl, h.arch, h.smem, h.maps, ?_, ?_, h.columns,
    by norm_num [blocks, launch,arg,List.getD,divider,ceilLog2], ?_, ?_⟩,
    h.grid, ⟨div 12 (.inl rfl),div 14 (.inr rfl)⟩,
    by norm_num [tiles, launch, two, Host.packed, FA4.launch,arg,List.getD]⟩
  · as_aux_lemma =>
    intro i hi m hm n hn
    obtain ⟨hb,he,-⟩ := maps hd (List.mem_append_left [8] hi) hm
    obtain ⟨hl,hu⟩ := reaches_in_span hn
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (hb.trans hl)
    rw [holds_eq,loc (Nat.mod_one _) (by omega) (by omega), Nat.add_sub_cancel_left]
    simp only [Option.any_some]
    exact stocked sq sk c data (by omega)
  · as_aux_lemma =>
    intro m hm
    refine ⟨fun n hn => ?_,(h.output m hm).2⟩
    obtain ⟨hb,he,-⟩ := maps hd (by simp) hm
    obtain ⟨hl,hu⟩ := reaches_in_span hn
    rw [loc (Nat.mod_one _) (by omega) (by omega)]
    rfl
  · as_aux_lemma =>
    intro r hr a _ b _
    norm_num [seqQ,arg,launch,List.getD] at hr
    have eq : lseAt (launch sq sk c data) r a b = 2^25 + 4*r := by
      norm_num [lseAt, arg,launch,List.getD]
    rw [eq]
    refine ⟨by omega, fun j hj => ?_, fun i hi m hm j _ => ?_⟩
    · rw [loc (Nat.mod_one _) (by omega) (by omega)]
      rfl
    · have := (maps hd hi hm).2.1
      exact not_reaches_of_apart (.inr (by omega))
  · as_aux_lemma =>
    intro r _ a ha b hb r' _ a' ha' b' hb' he
    norm_num [lseAt, batches, tiles, heads, blocks, arg,launch,List.getD,divider,ceilLog2] at ha ha' hb hb' he
    omega

/-- Decoding the launch's two consecutive initial bytes gives the supplied half. -/
theorem read (sq sk c : Nat) (d : KDecoded) (hn : n < 2^23) (hw : data n < 2^16) :
    let ℓ := launch sq sk c data
    initByte ℓ d (2^24 + 2*n) + 256 * initByte ℓ d (2^24 + 2*n + 1) = data n := by
  dsimp only
  unfold initByte
  rw [loc (Nat.mod_one _) (by omega) (by omega),loc (Nat.mod_one _) (by omega) (by omega),
    Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left]
  simp only [Option.map_some, KLaunch.init, Loc.init, launch,
    List.getElem?_cons_zero, Option.bind_some, byte, show 2*n < 2^24 by omega,
    show 2*n+1 < 2^24 by omega, ↓reduceIte]
  rw [show 2*n / 2 = n by omega,show (2*n+1) / 2 = n by omega,
    show 2*n%2 = 0 by omega, show (2*n+1)%2 = 1 by omega, pow_zero,pow_one,Nat.div_one]
  omega

private theorem aligned (xs : List Nat) (axes : List Axis) (h : ∀ a ∈ axes, a.stride % 2 = 0) :
    ((xs.zip axes).map fun p => p.1 * p.2.stride).sum % 2 = 0 := by
  induction xs generalizing axes with
  | nil => rfl
  | cons x xs ih =>
    cases axes with
    | nil => rfl
    | cons a axes =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [Nat.add_mod, Nat.mul_mod x, h a (by simp), ih axes (fun a ha => h a (.tail _ ha)),mul_zero]
      rfl

theorem zero_init (sq sk c : Nat) (data : Nat → Nat) (d : KDecoded) (h : 2^24 ≤ n) :
    (launch sq sk c data).init d (.heap 0 n) = .num 0 := by
  simp only [KLaunch.init, Loc.init, launch, List.getElem?_cons_zero, Option.bind_some,
    byte, not_lt.mpr h, ↓reduceIte]
  rfl

private theorem blank (sq sk c : Nat) (data : Nat → Nat) (d : KDecoded) (h : 2^25 ≤ n) :
    initByte (launch sq sk c data) d n = 0 := by
  unfold initByte
  by_cases hu : n < 2^24 + 2^35
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2^24 ≤ n by omega)
    rw [loc (Nat.mod_one _) (by omega) hu, Nat.add_sub_cancel_left]
    rw [Option.map_some, zero_init _ _ _ _ _ (by omega)]
  · have hv : (launch sq sk c data).allocLoc 1 n = none := by
      simp only [KLaunch.allocLoc, launch, Nat.mod_one, hu, List.zipIdx_cons, List.findSome?_cons, and_false, ↓reduceIte]
      rfl
    rw [hv]
    rfl

theorem word (hd : decodeKernelText text = .ok d) (hi : i ∈ [5,6,7,8])
    (hw : ∀ n, data n < 2^16) (xs : List Nat) :
    let w := word16 (launch sq sk c data) d i xs
    w = 0 ∨ ∃ n, w = data n := by
  dsimp only [word16]
  split
  case h_2 => exact Or.inl rfl
  rename_i a ha
  obtain ⟨m,hm,he⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨hl,_,_,hb,hs⟩ := maps hd hi hm
  unfold elemAddr at he
  split at he
  case isFalse => cases he
  have hv := Option.some.inj he
  have := aligned xs m.axes hs
  by_cases hu : a < 2^25
  · have eq : a = 2^24 + 2*((a-2^24)/2) := by omega
    obtain ⟨j,hj,rfl⟩ : ∃ j < 2^23, a = 2^24 + 2*j := ⟨_,by omega,eq⟩
    exact .inr ⟨j,read sq sk c d hj (hw _)⟩
  · rw [blank _ _ _ _ _ (by omega),blank _ _ _ _ _ (by omega)]
    exact .inl rfl

theorem values (hd : decodeKernelText text = .ok d)
    (hk : 1 ≤ sk ∧ sk ≤ 2^20) (hc : c < 2^32) (hp : (f32.ex false c).pos)
    (hw : ∀ n, data n < 2^16 ∧ (f16.ex false (data n)).fin ∧ |val f16 (data n)| ≤ 2^15) :
    TileInputs (launch sq sk c data) d := by
  have hc' : c % 4294967296 = c := Nat.mod_eq_of_lt hc
  have hk' : sk % 4294967296 = sk := Nat.mod_eq_of_lt (by omega)
  have finite (i) (hi : i ∈ [5,6,7]) (xs) : (f16.ex false (word16 (launch sq sk c data) d i xs)).fin = true := by
    rcases word (sq := sq) (sk := sk) (c := c) hd (List.mem_append_left [8] hi)
      (fun n => (hw n).1) xs with h | ⟨n,h⟩
    · rw [h]; rfl
    · rw [h]; exact (hw n).2.1
  refine ⟨⟨?_,finite,fun i hi xs => (Numerics.Operand.half (finite i (by simp at hi ⊢; omega) xs)).bound,?_⟩,
    ⟨fun i hi _ h => (maps hd hi h).2.2.1⟩,?_⟩
  · simpa [arg,launch,List.getD,hc'] using hp
  · intro xs
    rcases word (sq := sq) (sk := sk) (c := c) (i := 7) hd (by simp)
      (fun n => (hw n).1) xs with h | ⟨n,h⟩
    · rw [h,val, show f16.ex false 0 = .num false 0 1 (-24) from rfl]
      norm_num [Float.Ex.toRat]
    · rw [h]; exact (hw n).2.2
  · simpa [seqK,arg,launch,List.getD,hk'] using hk

#print axioms contract
#print axioms values

end Lachesis.FA4.Out.Sample
