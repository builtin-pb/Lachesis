import Proofs.Snapshot.Fp4Gemm.ValidUnits
import Proofs.Snapshot.Fp4Gemm.CellsCalls
import Proofs.Snapshot.Fp4Gemm.SumsBoxes
import Proofs.Snapshot.Fp4Gemm.LedgerRecords
import Proofs.Kit.Host
import Proofs.Kit.Sym

/-! # The calls that touch the input ring's bytes

`load_lays`: the box that each load of a step brings, byte by byte (`brought`). `Host.fills_box`: a load writes one buffer of the other CTA,
whole, with what it reads. `Fed`: a copy of factors and a multiply only read there, one
stage, each read in one CTA of the pair. -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Warp
open Flow (Term Valuation State Took)

/-! ## Loads -/

namespace Stage
/-- The variables outside shared memory: the parameters. -/
noncomputable def params' : List Var := program.V.vars.filter (·.space != .shared)

theorem params_only : ∀ q ∈ params', q.space = .param := by
  have : params'.all (·.space == .param) = true := by unfold params'; decide +kernel
  exact fun q hq => by simpa using List.all_eq_true.mp this q hq

/-- A byte of an input. -/
def Input (ℓ : KLaunch) (n : Nat) : Prop := ∃ x ∈ loaded ℓ program, x.1 ≤ n ∧ n < x.1 + x.2

theorem global_heap {ℓ : KLaunch} {t : Thread ℓ} {n : Nat} {l : Loc} (e : ((ℓ.prog program).env t).locate (.sp .global) 1 n = some l) : ℓ.allocLoc 1 n = some l :=
  KDecoded.global_alloc (ps := params') rfl params_only e
end Stage

theorem outer_byte {ℓ : KLaunch} {t : Thread ℓ} {sp : Space} (ne : sp ≠ .shared) {al a u o : Nat} : ((ℓ.prog program).env t).locate (.sp sp) al a ≠ some (octet u o) :=
  not_shared (ℓ := ℓ) (d := program) (c := t.1) (t := t.2) ne

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u o q j N : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The buffer that a load fills at stage `g`, and its length. -/
def slab (g : Nat) : Nat → Nat × Nat
  | 257 => (bufA g,16384) | 266 => (bufB g,16384) | 279 => (bufSA g,2048) | 291 => (bufSB g,2048) | _ => (bufSB g + 2048,2048)

theorem slab_spans {g : Nat} (hj : j < (slab g q).2) : Spans g ((slab g q).1 + j) 1 := by
  unfold slab at *; unfold Spans; split at hj <;> dsimp only at * <;> omega

/-- Each byte of a stage is one load's. -/
theorem slab_cover {g : Nat} (at_ : Spans g o 1) : ∃ q ∈ ships, ∃ j < (slab g q).2, o = (slab g q).1 + j := by
  rcases at_ with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨257,by decide,o - bufA g,by simp only [slab]; omega,by simp only [slab]; omega⟩
  · exact ⟨266,by decide,o - bufB g,by simp only [slab]; omega,by simp only [slab]; omega⟩
  · exact ⟨279,by decide,o - bufSA g,by simp only [slab]; omega,by simp only [slab]; omega⟩
  · by_cases h : o < bufSB g + 2048
    · exact ⟨291,by decide,o - bufSB g,by simp only [slab]; omega,by simp only [slab]; omega⟩
    · exact ⟨301,by decide,o - (bufSB g + 2048),by simp only [slab]; omega,by simp only [slab]; omega⟩

theorem slab_one {g q q' j j' : Nat} (hg : g < 5) (hq : q ∈ ships) (hq' : q' ∈ ships) (hj : j < (slab g q).2) (hj' : j' < (slab g q').2)
    (e : (slab g q).1 + j = (slab g q').1 + j') : q = q' := by
  have all : ∀ q ∈ ships, q = 257 ∨ q = 266 ∨ q = 279 ∨ q = 291 ∨ q = 301 := by decide
  rcases all q hq with rfl | rfl | rfl | rfl | rfl <;> rcases all q' hq' with rfl | rfl | rfl | rfl | rfl <;> first
    | rfl
    | (exfalso; simp only [slab,bufA,bufB,bufSA,bufSB] at hj hj' e; omega)

/-! ## The boxes of a step -/

/-- The tensors' addresses that the load of line `q` brings, in step `n` of cluster `z`, to the buffer of the CTA of rank `h`, place by place. -/
noncomputable def brought (ℓ : KLaunch) (z h n q j : Nat) : Option Nat :=
  let k := n % steps ℓ
  let row := tileOf ℓ z (n / steps ℓ) % high ℓ
  let col := tileOf ℓ z (n / steps ℓ) / high ℓ % wide ℓ
  match q with
  | 257 => numberAt (tensor ℓ program 2) (M ℓ) (K ℓ) (128 * k) (256 * row + 128 * h) j
  | 266 => numberAt (tensor ℓ program 4) (Fp4.N ℓ) (K ℓ) (128 * k) (256 * col + 128 * h) j
  | 279 => factorAt (tensor ℓ program 6) (M ℓ) (K ℓ) (4 * k) (2 * row + h) j
  | 291 => factorAt (tensor ℓ program 8) (Fp4.N ℓ) (K ℓ) (4 * k) (2 * col) j
  | _ => factorAt (tensor ℓ program 8) (Fp4.N ℓ) (K ℓ) (4 * k) (2 * col + 1) j

theorem tile_lt (h : Host ℓ) (t : Thread ℓ) (n : Nat) : 256 * (tileOf ℓ (pair t) n % high ℓ) + 256 ≤ 2^31 ∧ 256 * (tileOf ℓ (pair t) n / high ℓ % wide ℓ) + 256 ≤ 2^31 := by
  have row : tileOf ℓ (pair t) n % high ℓ < high ℓ := Nat.mod_lt _ (by have := h.sizes; unfold high tiles; omega)
  have col : tileOf ℓ (pair t) n / high ℓ % wide ℓ < wide ℓ := Nat.mod_lt _ (by have := h.sizes; unfold wide tiles; omega)
  have := h.sizes; have := h.small
  generalize tileOf ℓ (pair t) n % high ℓ = a at row ⊢
  generalize tileOf ℓ (pair t) n / high ℓ % wide ℓ = b at col ⊢
  unfold high tiles at row; unfold wide tiles at col
  omega

theorem step_small (h : Host ℓ) {k : Nat} (hk : k < steps ℓ) : 256 * k < 2^31 := by
  have := h.small.1; unfold steps tiles at hk; omega

/-- The call of a load, with the tensor's byte for each place of its buffer. -/
theorem load_lays (h : Host ℓ) (hq : q ∈ ships) {y : Nat → Nat} : ∃ a tile m, callAt t (inStep ℓ N q) y = load (rank t) (N % 5) (slab (N % 5) q).1 a tile ∧
    (Eₜ).tmap a = some m ∧
    Lays m (tile.map (toInt 32)) (place (rank t) (slab (N % 5) q).1) (slab (N % 5) q).2 (brought ℓ (pair t) (1 - rank t) N q) := by
  have maps := h.maps'
  have pos := steps_pos h
  have hk : N % steps ℓ < steps ℓ := Nat.mod_lt _ pos
  have ks := step_small h hk
  have ts := tile_lt h t (N / steps ℓ)
  have rk := rank_lt t
  suffices ∃ a tile m, callAt t (inStep ℓ N q) y = load (rank t) ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5) (slab ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5) q).1 a tile ∧
      (Eₜ).tmap a = some m ∧ Lays m (tile.map (toInt 32)) (place (rank t) (slab (N % 5) q).1) (slab (N % 5) q).2 (brought ℓ (pair t) (1 - rank t) N q) by
    rwa [Nat.div_add_mod'] at this
  -- the maps' elements are 4-bit numbers, so a box whose first coordinate is `256·k` begins at byte `128·k` (`Tmap.pack`)
  have num {b rows y dst : Nat} (hy : y < 2^31) (al : dst % 1024 = 0) : Lays (numbers b rows (K ℓ)) ([256 * (N % steps ℓ),y].map (toInt 32))
      (place (rank t) dst) 16384 (numberAt b rows (K ℓ) (128 * (N % steps ℓ)) y) := by
    rw [List.map_cons,List.map_cons,List.map_nil,toInt_small ks,toInt_small hy,show 256 * (N % steps ℓ) = 2 * (128 * (N % steps ℓ)) by ring]
    exact (numbers_lays (by unfold place; omega)).congr fun _ => number_at
  have fac {b rows z dst : Nat} (hz : z < 2^31) (al : dst % 128 = 0) : Lays (factors b rows (K ℓ)) ([0,4 * (N % steps ℓ),z].map (toInt 32))
      (place (rank t) dst) 2048 (factorAt b rows (K ℓ) (4 * (N % steps ℓ)) z) := by
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_nil,toInt_small (show 0 < 2^31 by decide),toInt_small (by omega),toInt_small hz]
    exact (factors_lays (by unfold place; omega)).congr fun _ => factor_at
  have all : ∀ q ∈ ships, q = 257 ∨ q = 266 ∨ q = 279 ∨ q = 291 ∨ q = 301 := by decide
  rcases all q hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,rfl,maps.1,(num (by dsimp only [inStep]; omega) (by simp only [slab,bufA]; omega))⟩
  · exact ⟨_,_,_,rfl,maps.2.1,(num (by dsimp only [inStep]; omega) (by simp only [slab,bufB]; omega))⟩
  · exact ⟨_,_,_,rfl,maps.2.2.1,(fac (by dsimp only [inStep]; omega) (by simp only [slab,bufSA]; omega))⟩
  · exact ⟨_,_,_,rfl,maps.2.2.2.1,(fac (by dsimp only [inStep]; omega) (by simp only [slab,bufSB]; omega))⟩
  · exact ⟨_,_,_,rfl,maps.2.2.2.1,(fac (by dsimp only [inStep]; omega) (by simp only [slab,bufSB]; omega))⟩

theorem numberAt_in {base rows K x y j : Nat} (e : numberAt base rows K x y j = some g) : base ≤ g ∧ g < base + rows * (K / 2) := by
  unfold numberAt at e
  split at e
  · rename_i ok
    cases e
    have := Nat.mul_le_mul_left (K / 2) (show y + j / 128 + 1 ≤ rows from ok.1)
    rw [Nat.mul_succ,Nat.mul_comm _ rows] at this
    omega
  · cases e

theorem factorAt_in {base rows K y z j : Nat} (e : factorAt base rows K y z j = some g) : base ≤ g ∧ g < base + 512 * (tiles rows 128 * tiles K 64) := by
  unfold factorAt at e
  split at e
  · rename_i ok
    cases e
    have := Nat.mul_le_mul_left (tiles K 64) (show z + 1 ≤ tiles rows 128 from ok.2)
    rw [Nat.mul_succ,Nat.mul_comm _ (tiles rows 128)] at this
    omega
  · cases e

/-- What a box brings is an input's. -/
theorem brought_input {z n' : Nat} (e : brought ℓ z n' N q j = some g) : Stage.Input ℓ g := by
  unfold brought at e
  dsimp only at e
  split at e
  · exact ⟨_,by simp only [loaded]; exact .head _,numberAt_in e⟩
  · exact ⟨_,by simp only [loaded]; exact .tail _ (.head _),numberAt_in e⟩
  · exact ⟨_,by simp only [loaded]; exact .tail _ (.tail _ (.head _)),factorAt_in e⟩
  · exact ⟨_,by simp only [loaded]; exact .tail _ (.tail _ (.tail _ (.head _))),factorAt_in e⟩
  · exact ⟨_,by simp only [loaded]; exact .tail _ (.tail _ (.tail _ (.head _))),factorAt_in e⟩

/-- **What a load of a box leaves**: it writes its buffer in the other CTA of the pair, whole: at place `j` the tensor's byte at address `f j`,
which it reads at the same place of its list, or a zero where `f j` is none. -/
theorem Host.fills_box (h : Host ℓ) {i dst a total : Nat} {tile : List Nat} {m : Tmap} {f : Nat → Option Nat} (hi : i < 5) (into : dst + total ≤ 228352)
    (placed : (Eₜ).tmap a = some m) (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f)
    (run : Took Eₜ s (load (rank t) i dst a tile) r z) : ∃ ls ld lf n v w, r = tileRec ls ld (bytes (2 * pair t) (full' i) 8) lf n v w ∧
      (∀ l ∈ ls, ∃ j g, f j = some g ∧ ℓ.allocLoc 1 g = some l) ∧ (∀ l, l ∈ ld ++ lf ↔ ∃ j < total, l = octet (other t) (dst + j)) ∧
      (∀ (p : Nat) l, ld[p]? = some l → ∃ j < total, ∃ g l', l = octet (other t) (dst + j) ∧ f j = some g ∧ ℓ.allocLoc 1 g = some l' ∧ ls[p]? = some l') ∧
      ∀ l ∈ lf, ∃ j < total, l = octet (other t) (dst + j) ∧ f j = none := by
  obtain ⟨ad,there⟩ := Host.single (t := t)
  have word : full' i < 228352 ∧ full' i + 8 ≤ 228352 ∧ full' i % 8 = 0 := by unfold full'; omega
  have rt := rank_lt t
  obtain ⟨ps,ls,ld,lm,lf,v,w,got,hs,hd,hz,sg,rfl,_⟩ := Shape.copied there placed run
  have back : Lachesis.route true (1 - rank t) 0 = 0 := by simp only [Lachesis.route,ite_true]; omega
  dsimp only at sg hd hz
  rw [h.load_to there (by decide) word.1,Option.bind_some] at sg
  simp only [ite_true] at sg
  rw [h.ranked (by omega) word.1,h.ranked (by decide) word.1,Option.bind_some,Option.bind_some,back,h.mapa (by omega) (by decide) word.1,Option.bind_some,
    h.mbar (.pair 0 (by decide)) word.2.1 word.2.2] at sg
  obtain rfl := Option.some.inj sg
  have to_ {j : Nat} (hj : j < total) : (ad (place (rank t) dst + j)).bind ((Eₜ).locate .cluster 1) = some (octet (other t) (dst + j)) := by
    rw [place_add,h.load_to there rt (by omega),Option.bind_some,h.located (.pair _ (by omega)) (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl
  have at_ {p : Option Nat × Nat} (hp : p ∈ ps) {l : Loc} (e : (ad p.2).bind ((Eₜ).locate .cluster 1) = some l) : ∃ j < total, l = octet (other t) (dst + j) ∧ p.1 = f j := by
    obtain ⟨j,hj,rfl⟩ := (box.mem got).mp hp
    exact ⟨j,hj,(Option.some.inj ((to_ hj).symm.trans e)).symm,rfl⟩
  have copies (p : Nat) (l) (hl : ld[p]? = some l) : ∃ j < total, ∃ g l', l = octet (other t) (dst + j) ∧ f j = some g ∧ ℓ.allocLoc 1 g = some l' ∧ ls[p]? = some l' := by
    have e := (Front.mapM_getElem? hd).2 p
    rw [hl] at e
    obtain ⟨q,hq,e⟩ := Option.bind_eq_some_iff.mp e
    have mem := List.mem_filter.mp (List.mem_of_getElem? hq)
    obtain ⟨j,hj,rfl,g⟩ := at_ mem.1 e
    obtain ⟨a',ha⟩ := Option.isSome_iff_exists.mp mem.2
    have e' := (Front.mapM_getElem? hs).2 p
    rw [kept_at,hq,Option.bind_some,ha,Option.bind_some] at e'
    have lt := (List.getElem?_eq_some_iff.mp hl).1
    rw [(Front.mapM_getElem? hd).1,← kept_length,← (Front.mapM_getElem? hs).1] at lt
    have hl' := List.getElem?_eq_getElem lt
    exact ⟨j,hj,a',_,rfl,by rw [← g,ha],Stage.global_heap (e'.trans hl'),hl'⟩
  have zeros (l) (hl : l ∈ lf) : ∃ j < total, l = octet (other t) (dst + j) ∧ f j = none := by
    obtain ⟨q,hq,e⟩ := mapM_mem hz _ hl
    have mem := List.mem_filter.mp hq
    obtain ⟨j,hj,rfl,g⟩ := at_ mem.1 e
    exact ⟨j,hj,rfl,by rw [← g]; simpa using mem.2⟩
  refine ⟨ls,ld,lf,_,v,w,rfl,fun l m => ?_,fun l => ⟨fun hl => ?_,?_⟩,copies,zeros⟩
  · obtain ⟨n,hn,e⟩ := mapM_mem hs _ m
    obtain ⟨p,hp,g⟩ := List.mem_filterMap.mp hn
    obtain ⟨j,_,rfl⟩ := (box.mem got).mp hp
    exact ⟨j,n,g,Stage.global_heap e⟩
  · rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp hl; obtain ⟨j,hj,_,_,e,_⟩ := copies p l hp; exact ⟨j,hj,e⟩
    · obtain ⟨j,hj,e,_⟩ := zeros l hl; exact ⟨j,hj,e⟩
  · rintro ⟨j,hj,rfl⟩
    have hp := (box.mem got).mpr ⟨j,hj,rfl⟩
    rw [List.mem_append]
    cases some' : (f j).isSome with
    | true =>
      obtain ⟨l,hl,e⟩ := Sym.mapM_some_mem hd _ (List.mem_filter.mpr ⟨hp,some'⟩)
      rw [to_ hj] at e; exact .inl (Option.some.inj e ▸ hl)
    | false =>
      obtain ⟨l,hl,e⟩ := Sym.mapM_some_mem hz _ (List.mem_filter.mpr ⟨hp,by simpa using some'⟩)
      rw [to_ hj] at e; exact .inr (Option.some.inj e ▸ hl)

/-! ## Reads for the matrix unit -/

/-- What a copy of factors or a multiply leaves: issues alone, and units that write no shared byte and read those of stage `s`,
each time in one CTA of the pair. -/
structure Fed (t : Thread ℓ) (s : Nat) (r : StepOut Loc) : Prop where
  own : ∃ op : AsyncOp, op.committed ∧ r.own = [r.unit.map fun _ => .issue op]
  unit : ∀ us ∈ r.unit, ∀ a ∈ us, ∀ u o, octet u o ∈ a.fp → (∃ v, a.op = .read .weak (.feed .src) v) ∧
    ∃ q < 2, ∀ l ∈ a.fp, ∃ o', Spans s o' 1 ∧ l = octet (2 * pair t + q) o'

/-- A copy of factors. -/
theorem Host.factor_fed (h : Host ℓ) {i q : Nat} (hq : q < 12) (run : Took Eₜ s (Fp4.factor (464 + 4 * q) (fillFrom (i % 5) q)) r z) : Fed t (i % 5) r := by
  obtain ⟨own,eight,each⟩ := h.copies_units hq run
  refine ⟨⟨.tcCp true,rfl,by rw [own,List.map_const',eight]⟩,fun us hu a ha u o at_ => ?_⟩
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨src,v,dst,rfl,out,cells⟩ := each k us hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨⟨_,rfl⟩,k/4,by have := (List.getElem?_eq_some_iff.mp hk).1; omega,out⟩
  · obtain ⟨_,_,e,_⟩ := (cells _).mp at_; cases e

/-- A multiply. -/
theorem Host.multiply_fed (h : Host ℓ) {i n j sa sb acc : Nat} (hn : n < 5) (hj : j < 4) (ha : sa + 4 ≤ 512) (hb : sb + 8 ≤ 512)
    (run : Took Eₜ s (Fp4.multiply i n j sa sb acc) r z) : Fed t n r := by
  obtain ⟨own,two,each⟩ := h.multiply_units hn hj ha hb run
  refine ⟨⟨_,rfl,by rw [own,List.map_const',two]⟩,fun us hu a ha u o at_ => ?_⟩
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hu
  have no {u' : Nat} {P : Nat → Nat → Prop} (c : Covers a.fp u' P) : False := by obtain ⟨_,_,e,_⟩ := (c _).mp at_; cases e
  rcases (each k us hk).2.2.2 a ha with out | ⟨_,c⟩ | ⟨_,c | c⟩
  · exact out
  all_goals exact (no c).elim

end Lachesis.Fp4
