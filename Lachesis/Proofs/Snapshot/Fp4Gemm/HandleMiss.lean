import Proofs.Snapshot.Fp4Gemm.Space
import Proofs.Snapshot.Shared.Project.Allocate
import Proofs.Snapshot.Fp8Gemm.Grant.Only

/-! # Which records write the word that holds Tensor Memory's address

The word is bytes 104 to 107 of a CTA's array (`hand`). Most instructions write no shared memory at all (`mute`); a store, an
initialization, an arrival and a commit write where their address says (`aims`), so they miss the word where that address is
known and beside it; a load of a box fills its buffer and signals its stage. What remains is the allocation. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

/-- A byte of the word in CTA `u`. -/
abbrev word' (u j : Nat) : Loc := octet u (hand + j)

/-- Instructions that write no shared memory. -/
def mute : Instr Nat → Bool
  | .ld .. | .waitLoop .. | .mma .. | .tcCp .. | .createPolicy .. => true
  | .cpBulk (.sp .global) (.sp .shared) _ _ (.tile [_]) none none false => true
  | i => avoidsShared i

/-- Where an instruction writes shared memory: the window, the address, how many bytes. -/
def aims : Instr Nat → Option (Win × Src Nat × Nat)
  | .st _ (.sp .shared) 4 a xs => some (.sp .shared,a,4*xs.length)
  | .mbInit a _ => some (.sp .shared,a,8)
  | .arrive _ w _ a _ _ => some (w,a,8)
  | .commit a _ => some (.cluster,a,8)
  | _ => none

/-- `len` bytes from `o`, where a barrier may stand, beside the word. -/
def clear (o len : Nat) : Bool := o + len ≤ 228352 && (o + len ≤ 104 || 108 ≤ o) && o % 8 == 0

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u j o : Nat} {i : Instr Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

theorem beside {v o len : Nat} (c : clear o len) (hj : j < 4) (m : word' u j ∈ bytes v o len) : False := by
  simp only [clear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  obtain ⟨_,_,_⟩ := octet_mem.mp m
  have : hand = 104 := rfl
  omega

/-- No word of an allocator, no hand-over byte and no byte of a CTA's array. -/
def Away (l : Loc) : Prop := ∀ u, l ≠ .alloc u ∧ l ≠ .hand u ∧ ∀ o, l ≠ octet u o

/-- So is each cell that a tensor address names, and its fellow in the other CTA. -/
theorem located_away {al n : Nat} {l : Loc} (at_ : (Eₜ).locate (.sp .tmem) al n = some l) : Away l := fun u => by
  have here := Warp.located (ℓ := ℓ) (d := program) (t := t) at_
  exact ⟨fun e => by (rw [e] at here; cases here),fun e => by (rw [e] at here; cases here),
    fun o e => not_shared (ℓ := ℓ) (d := program) (c := t.1) (t := t.2) (by decide) (e ▸ at_)⟩
theorem peer_away {c : Fin ℓ.nctas} {l l' : Loc} (away : Away l) (go : (pairOf ℓ.clusters c).peer l = some l') : Away l' := fun u => by
  refine ⟨?_,?_,fun o => ?_⟩ <;> rintro rfl <;> cases l <;> simp [pairOf,octet] at go
  exact (away _).1 rfl

/-- Instructions that fill Tensor Memory, read it or set how it is read. -/
def draws : Instr Nat → Bool | .mma .. | .tcCp .. | .tcLd .. | .createPolicy .. => true | _ => false

/-- They write nothing else, beside their warp's meeting. -/
theorem draws_cells {l : Loc} (ok : draws i) (run : Took Eₜ s i r z) (hit : Touch r l true) : Away l ∨ l = (Eₜ).meet s.meets := by
  revert hit
  have cellOf {side : Side Loc} (tm : side.tm = some ∨ side.tm = (pairOf ℓ.clusters t.1).peer) {n : Nat} {l : Loc}
      (at_ : (Eₜ).locate (.sp .tmem) 1 n = some l) {l' : Loc} (e : side.tm l = some l') : Away l' := by
    rcases tm with tm | tm <;> rw [tm] at e
    · exact Option.some.inj e ▸ located_away at_
    · exact peer_away (located_away at_) e
  have sideOf {ss : List (Side Loc)} (sides : (Eₜ).sides = some ss) {side : Side Loc} (mem : side ∈ ss) :
      side.tm = some ∨ side.tm = (pairOf ℓ.clusters t.1).peer := by
    simp only [Env.sides,show (Eₜ).pair = some (pairOf ℓ.clusters t.1) from ite_eq_left (e := none) grouped,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at sides
    obtain ⟨rk,_,rfl⟩ := sides
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> dsimp only <;> split <;> simp
  obtain ⟨cs,step⟩ := run
  cases i <;> try contradiction
  case createPolicy =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    cases_type* Exists And
    subst_vars
    rintro (⟨hs,_⟩|⟨hu,_⟩) <;> contradiction
  case tcLd =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,step⟩ := step
    rcases tcIssue_cases step with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> rintro (⟨hs,ha,mem,wr⟩|⟨hu,ha,_,wr⟩)
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl <;> simp [meetEv] at ha <;> subst ha <;> exact .inr (List.mem_singleton.mp mem)
    · obtain rfl := List.mem_singleton.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; cases wr
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp [meetEv] at ha
    · obtain rfl := List.mem_singleton.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; cases wr
  case tcCp =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,ss,sides,_,_,us,hus,rfl,_⟩ := step
    rintro (⟨hs,ha,_,_⟩ | ⟨hu,ha,m,wr⟩)
    · cases List.mem_singleton.mp hs
      simp at ha
    obtain ⟨⟨⟨c,q⟩,_⟩,mem,eq⟩ := mapM_mem hus _ hu
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨ls,_,xs,hx,cs,hc,rfl⟩ := eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · cases wr
    obtain ⟨x,hx',there⟩ := mapM_mem hc _ m
    obtain ⟨_,_,cell⟩ := mapM_mem hx _ hx'
    have : c ∈ ss := by
      obtain ⟨c',hc',q',_,e⟩ : ∃ c' ∈ ss, ∃ q' ∈ _, (c',q') = (c,q) := by simpa using (List.of_mem_zip mem).1
      cases e; exact hc'
    exact .inl (cellOf (sideOf sides this) cell there)
  case mma =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨m,_,ss,sides,_,_,g,_,us,units,rfl,_⟩ := step
    rintro (⟨hs,ha,_,_⟩|⟨hu,ha,mem,wr⟩)
    · obtain rfl := List.mem_singleton.mp hs
      obtain ⟨_,_,eq⟩ := List.mem_map.mp ha
      cases eq
    obtain ⟨⟨q,vs,ws⟩,_,hx⟩ := mapM_mem units _ hu
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hx
    obtain ⟨rs,_,side,at_,ds,cells,_,_,rfl⟩ := hx
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp ha
      simp [Op.writes] at wr
    obtain ⟨_,ha⟩ := List.mem_ite_nil_left.mp ha
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨⟨_,n⟩,_,eq⟩ := mapM_mem cells _ mem
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
    obtain ⟨l,loc,eq⟩ := eq
    exact .inl (cellOf (sideOf sides (List.mem_of_getElem? at_)) loc eq)

theorem Host.scaled (_ : Host ℓ) {sh : CpShape} {d x : Src Nat} {o' : Nat} (run : Took Eₜ s (.tcCp sh d o' x) r z) : ¬Touch r (octet u o) true := fun hit => by
  exact (draws_cells rfl run hit).elim (fun a => (a u).2.2 o rfl) nofun

theorem Host.mutes (h : Host ℓ) (quiet : mute i) (run : Took Eₜ s i r z) : ¬Touch r (octet u o) true := by
  intro hit
  unfold mute at quiet
  split at quiet
  · exact Touch.load_only run hit
  · exact Touch.wait_only run hit
  · exact Touch.multiply run hit
  · exact h.scaled run hit
  · obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,rfl,_⟩ := step
    rcases hit with ⟨hs,_⟩ | ⟨hu,_⟩
    · cases hs
    · cases hu
  · exact Touch.outbound run hit
  · rw [hit.shared run] at quiet; cases quiet

/-- `mapa` keeps the offset. -/
theorem Host.moved (h : Host ℓ) {q o p b : Nat} (hq : q < 2) (ho : o < 228352) (m : (Eₜ).mapa (place q o) p = some b) : p < 2 ∧ b = place p o := by
  have hp : p < 2 := by
    obtain ⟨div,_⟩ := place_window (r := q) ho
    change mapaOf (PTX.vol ℓ.cluster) (place q o) p = _ at m
    rw [mapaOf,h.volume,div] at m
    split at m
    · rename_i c; exact c.2
    · cases m
  rw [h.mapa hq hp ho] at m
  exact ⟨hp,(Option.some.inj m).symm⟩

theorem Host.delivered (h : Host ℓ) {q o b : Nat} (hq : q < 2) (ho : o < 228352) {mask : Option Nat} {sp : Win} {ad : Nat → Option Nat}
    (mem : (sp,ad) ∈ (Eₜ).dests .cluster mask) (go : ad (place q o) = some b) : sp = .cluster ∧ ∃ p < 2, b = place p o := by
  cases mask with
  | none =>
    cases List.mem_singleton.mp mem
    cases go; exact ⟨rfl,q,hq,rfl⟩
  | some m =>
    obtain ⟨p,_,e⟩ := List.mem_map.mp mem
    cases e
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at go
    obtain ⟨_,_,go⟩ := go
    obtain ⟨hp,rfl⟩ := h.moved hq ho go
    exact ⟨rfl,p,hp,rfl⟩

/-- **An instruction whose address is known writes the bytes there**, through its CTA's own window in its own array. -/
theorem Host.struck (h : Host ℓ) {l : Loc} {w : Win} {a : Src Nat} {len q o v : Nat} {b : Bool} (ai : aims i = some (w,a,len)) (ha : s.val Eₜ a = some (place q o))
    (n : Names t w q v) (fits : o + len ≤ 228352 ∧ o % 8 = 0) (run : Took Eₜ s i r z) (hit : Touch r l b) : ∃ v', l ∈ bytes v' o len ∧ (w = .sp .shared → v' = v) := by
  unfold aims at ai
  split at ai <;> cases ai
  · obtain ⟨i,hi,k,hk,loc⟩ := hit.store run ha
    rw [Nat.add_assoc,place_add,h.located n (by omega) (Nat.mod_one _) (Nat.mod_one _)] at loc
    exact ⟨v,by rw [← Option.some.inj loc]; exact octet_mem.mpr ⟨rfl,by omega,by omega⟩,fun _ => rfl⟩
  · exact ⟨v,hit.init run ha (h.mbar n fits.1 fits.2),fun _ => rfl⟩
  · exact ⟨v,hit.arrive run ha (h.mbar n fits.1 fits.2),fun _ => rfl⟩
  · obtain ⟨mask,sp,ad,b,ls,_,mem,go,mb,m⟩ := hit.commit run ha
    cases n with
    | pair q hq =>
      obtain ⟨rfl,p,hp,rfl⟩ := h.delivered hq (by omega) mem go
      rw [h.mbar (.pair p hp) fits.1 fits.2] at mb
      cases mb
      exact ⟨_,m,nofun⟩

theorem clear_fits {o len : Nat} (c : clear o len) : o + len ≤ 228352 ∧ o % 8 = 0 := by
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c; exact ⟨c.1.1,c.2⟩

/-- **An instruction whose address is known, beside the word, misses it.** -/
theorem Host.aside (h : Host ℓ) {w : Win} {a : Src Nat} {len q o v : Nat} (ai : aims i = some (w,a,len)) (ha : s.val Eₜ a = some (place q o))
    (n : Names t w q v) (c : clear o len) (hj : j < 4) (run : Took Eₜ s i r z) : ¬Touch r (word' u j) true := fun hit =>
  have ⟨_,m,_⟩ := h.struck ai ha n (clear_fits c) run hit
  beside c hj m

end Lachesis.Fp4
