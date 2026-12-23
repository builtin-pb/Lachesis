import Proofs.Snapshot.Fp4Gemm.Beats
import Proofs.Snapshot.Fp4Gemm.Ready.Matrix
import Proofs.Snapshot.Fp4Gemm.Static.Steps
import Proofs.Kit.Warp.Slots
import Proofs.Kit.Barriers.Continue.Words

/-! # The kinds of call, each with what its step needs -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Flow

/-- What a call asks of the state beside its operands. -/
def Fit (s : State) : Instr Nat → Prop
  | .policy (.imm p) => p % 2^64 ∈ s.policies
  | .cluArrive _ => s.clu % 2 = 0
  | .cluWait => s.clu % 2 = 1
  | _ => True

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {s : State}

section
variable {L : Type} {e : Env Nat L} {d p : Nat}

theorem arrived {o : Wr} (fit : Fit s (.cluArrive o)) : Can e s (.cluArrive o) := half (.inr ⟨⟨_,rfl⟩,fit⟩)
theorem joined (fit : Fit s .cluWait) : Can e s .cluWait := half (.inl ⟨rfl,fit⟩)

theorem hinted (fit : Fit s (.policy (.imm p))) : Can e s (.policy (.imm p)) :=
  have ok : p % 2^64 ∈ s.policies := fit
  Barriers.Operands.existsStep (c := ()) (by simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left ok]; rfl)

theorem created : Can e s (.createPolicy d (.imm 1065353216)) := by
  have ok : (Float.f32.ex false 1065353216).cmp (.num false 0 1 0) = some .gt ∧
      (Float.f32.ex false 1065353216).cmp (.num false 1 1 0) ≠ some .gt := by decide +kernel
  exact Barriers.Operands.existsStep (c := 0) (by simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left ok]; rfl)

theorem fenced {f : Fence} : Can e s (.fence f) := plain.can (xs := []) rfl rfl rfl
theorem waitsTc {b : Bool} : Can e s (.tcWait b) := plain.can (xs := []) rfl rfl rfl
theorem committed {b : Bool} : Can e s (.groupCommit b) := plain.can (xs := []) rfl rfl rfl
theorem awaited {w : AsyncWait} : Can e s (.asyncWait w) := plain.can (xs := []) rfl rfl rfl
theorem exits : Can e s .exit := plain.can (xs := []) rfl rfl rfl

theorem prefetched (placed : (e.tmap p).isSome) : Can e s (.prefetchMap (.imm p)) :=
  Barriers.Operands.existsStep (c := ()) (by simp [Instr.step,TState.val,guard,placed])

theorem bars {n m : Nat} (ok : (n % 2^32 < 16 && (if m % 2^32 = 0 then true else m % 2^32 % 32 == 0)) = true) :
    Can e s (.bar (.imm n) (.imm m) .sync) := Barriers.Footprints.named (.inl rfl) rfl rfl ok

theorem shared {v : Nat} : Can e s (share d p v) := plain.can (xs := [.imm v]) rfl rfl rfl
end

local notation "Eₜ" => Prog.env (ℓ.prog program) t

namespace Host
variable (h : Host ℓ)
include h

/-- A vote has a step while the warp has a lane it can elect. -/
theorem voted (el : Eligible s) {d p : Nat} : Can Eₜ s (vote d p) := by
  obtain ⟨z,hz,el⟩ := el
  have here : (Eₜ).lanes.testBit z := by
    change (ℓ.env program t.1 t.2).lanes.testBit z
    have := t.2.isLt; have := h.threads
    rw [KLaunch.env_lanes,List.filter_eq_self.2 (fun k hk => decide_eq_true (by have := List.mem_range.mp hk; omega)),sum_two_pow,
      Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hz
  refine Barriers.Operands.existsStep (c := ((fun _ => none,.num 0,.num 0),z)) ?_
  simp only [vote,Instr.step,guard,here,el,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,meetStep,Instr.mask,TState.val]
  rfl

variable {o : Nat}

theorem waited (hi : o + 8 ≤ 228352) (al : o % 8 = 0) {q : Rd} {sc : Scope} {d b : Nat} : Can Eₜ s (wait q sc d (place (rank t) o) b) :=
  waits rfl (by rw [h.mbar .own hi al]; rfl) rfl rfl

theorem readied (hi : o + 8 ≤ 228352) (al : o % 8 = 0) {n : Nat} (hn : (mbCount (n % 2^32)).isSome) :
    Can Eₜ s (.mbInit (.imm (place (rank t) o)) (.imm n)) := starts rfl (by rw [h.mbar .own hi al]; rfl) rfl hn

theorem posted {sp : Win} {r v : Nat} (n : Names t sp r v) (hi : o + 8 ≤ 228352) (al : o % 8 = 0) {q : Strength (Rd × Wr)} {d x : Nat} :
    Can Eₜ s (.arrive q sp d (.imm (place r o)) (.imm 1) (.imm x)) := posts rfl (by rw [h.mbar n hi al]; rfl) rfl rfl rfl

/-- A commit of the pair's two words. -/
theorem commitBoth (hi : o + 8 ≤ 228352) (al : o % 8 = 0) : Can Eₜ s (.commit (.imm (place (rank t) o)) (some (.imm 3))) := by
  refine commits (x := place (rank t) o) (m := 3) rfl rfl fun z hz => ?_
  have := List.mem_map_of_mem (f := fun d : Win × (Nat → Option Nat) => (d.1,d.2 (place (rank t) o))) hz
  rw [h.both (rank_lt t) (by omega)] at this
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at this
  rcases this with ⟨w,g⟩ | ⟨w,g⟩ <;> rw [w,g,Option.bind_some,h.mbar (.pair _ (by decide)) hi al] <;> rfl

theorem peeked (hi : o + 4 ≤ 228352) (al : o % 4 = 0) {q : Strength Rd} {d : Nat} :
    Can Eₜ s (.ld q (.sp .shared) 4 [d] (.imm (place (rank t) o))) :=
  Barriers.Operands.load rfl (by rw [List.length_singleton,h.elems (w := 4) (m := 1) .own (by decide) (by omega) (by decide) (by omega)]; rfl)

theorem kept (hi : o + 16 ≤ 228352) (al : o % 16 = 0) {q : Strength Wr} {xs : List Nat} (four : xs.length = 4) :
    Can Eₜ s (.st q (.sp .shared) 4 (.imm (place (rank t) o)) (xs.map .imm)) :=
  puts rfl (by rw [List.length_map,four,h.elems (w := 4) (m := 4) .own (by decide) (by omega) (by decide) (by omega)]; rfl) (by rw [imms]; rfl)

theorem can_mapa (ho : o < 228352) {d q : Nat} (hq : q < 2) : Can Eₜ s (.mapa d (.imm (place (rank t) o)) (.imm q)) :=
  Static.maps rfl rfl (by rw [h.mapa (rank_lt t) hq ho]; rfl)

/-- Four words of a lane's row of a stage. -/
theorem keeps {i j : Nat} (hi : i < 4) (hj : j < 4) {xs : List Nat} (four : xs.length = 4) {x : Nat → Nat} :
    Can Eₜ s (keep (rank t) t.2.val i j xs x) := by
  have tid := t.2.isLt; have := h.threads
  have small : j ^^^ (t.2.val / 2 % 4) < 4 := Nat.xor_lt_two_pow (n := 2) hj (Nat.mod_lt _ (by decide))
  have := h.kept (t := t) (s := s) (o := stagedAt i + 64 * t.2.val + 16 * (j ^^^ (t.2.val / 2 % 4))) (q := .weak) (xs := xs.map x)
    (by unfold stagedAt; omega) (by unfold stagedAt; omega) (by rw [List.length_map,four])
  rwa [List.map_map] at this

/-- The load of `alpha`. -/
theorem can_alpha {q : Strength Rd} {d : Nat} : Can Eₜ s (.ld q (.sp .global) 4 [d] (.imm (alpha ℓ))) := by
  have held := h.held (alpha ℓ,4) (by simp [loaded])
  have byte (j : Nat) (hj : j < 4) := held.some (t := t) hj
  refine Barriers.Operands.load rfl ?_
  have whole : ((Eₜ).locate (.sp .global) (4 * 1) (alpha ℓ)).isSome := by
    refine Barriers.Tiles.global ?_
    have := held 0 (show 0 < 4 by decide)
    rw [Nat.add_zero] at this
    have al := h.aligned.2.2
    rw [KLaunch.allocLoc,ite_eq_left (Nat.mod_one _)] at this
    rw [KLaunch.allocLoc,ite_eq_left al]
    exact Option.isSome_of_any this
  simp only [Env.elems,List.length_singleton,whole,guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_isSome fun i hi => mapM_isSome fun j hj => ?_
  have := List.mem_range.mp hi
  rw [show i = 0 by omega,Nat.zero_mul,Nat.add_zero]
  exact byte j (List.mem_range.mp hj)

theorem granted : Can Eₜ s (.alloc (.imm (place (rank t) hand)) (.imm 512)) := by
  refine Can.allocate (h.sides t) (fun b hb => ?_) rfl rfl (k := 16) rfl (by rw [h.stretch .own (by decide) (by decide) (by decide) (by decide)]; rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨by rw [(h.side_tm (t := t) (q := 0) (by decide)).1]; rfl,fun r c => by rw [(h.side_tm (t := t) (q := 0) (by decide)).2]; rfl⟩
  · exact ⟨by rw [(h.side_tm (t := t) (q := 1) (by decide)).1]; rfl,fun r c => by rw [(h.side_tm (t := t) (q := 1) (by decide)).2]; rfl⟩

/-- The maps, at the addresses in the text. -/
theorem maps' : ℓ.maps.lookup 4398047297536 = some (numbers (tensor ℓ program 2) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup 4398047821824 = some (numbers (tensor ℓ program 4) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup 4398048346112 = some (factors (tensor ℓ program 6) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup 4398048870400 = some (factors (tensor ℓ program 8) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup 4398049394688 = some (output (tensor ℓ program 10) (M ℓ) (N ℓ)) := by
  obtain ⟨a,b,c,d,e⟩ := params
  rw [← a,← b,← c,← d,← e]; exact h.maps.2

theorem prefetches {a : Nat} (mem : a ∈ [4398047297536,4398047821824,4398048346112,4398048870400,4398049394688]) :
    Can Eₜ s (.prefetchMap (.imm a)) := by
  obtain ⟨a,b,c,d,e⟩ := h.maps'
  refine prefetched (show (ℓ.maps.lookup _).isSome from ?_)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp only [a,b,c,d,e] <;> rfl

end Host

theorem frees : Can Eₜ s (.dealloc (.imm 0) (.imm 512)) := Can.free (o := 0) (k := 16) rfl rfl rfl (by decide)

/-- A warp's lane loads its 32 columns. -/
theorem fetched {ds : List Nat} {c : Nat} (warp : t.2.val < 128) (len : ds.length = 32) (hc : c + 32 ≤ 512) :
    Can Eₜ s (.tcLd .s32x32b false ds (.imm (2097152 * (t.2.val / 32) + c)) 0 0) := by
  have cells : ((Eₜ).tcCells .s32x32b false ds.length (tmemAt (2097152 * (t.2.val / 32) + c) 0 0) 0).isSome := by
    refine mapM_isSome fun b hb => ?_
    simp only [List.mem_flatMap,List.mem_map,List.mem_range,len] at hb
    obtain ⟨j,hj,k,hk,rfl⟩ := hb
    have lane : (Eₜ).lane.val = t.2.val % 32 := rfl
    have tid : (Eₜ).tid = t.2.val := rfl
    simp only [TcShape.off,lane,tid,wgThreads,reduceCtorEq,false_and,ite_false,Bool.false_eq_true] at hk ⊢
    have at_ : tmemAt (tmemAt (2097152 * (t.2.val / 32) + c) 0 0) (t.2.val % 32) (1 * j + k + 0) = 65536 * t.2.val + (c + j) := by
      unfold tmemAt; omega
    rw [at_,ite_eq_left (by unfold tmemLane; omega)]
    exact Option.isSome_iff_exists.mpr ⟨_,locate_cell ℓ program t.1 t.2 (by omega) (by omega)⟩
  obtain ⟨ls,hls⟩ := Option.isSome_iff_exists.mp cells
  refine Barriers.Operands.existsStep (c := ((fun _ => none,.num 0,.num 0),ls.map fun _ => (.num 0,0))) ?_
  have good : (ls.map fun _ => ((.num 0,0) : Val × Nat)).length = ls.length ∧ ∀ c ∈ ls.map fun _ => ((.num 0,0) : Val × Nat), Loaded 4 c.1 c.2 :=
    ⟨List.length_map _,fun c hc => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc; rfl⟩
  obtain ⟨s',hs⟩ := tcLdStep_some (s := s) (t := .imm (2097152 * (t.2.val / 32) + c)) (o := 0) (h := 0) (pk := false) (sh := .s32x32b)
    (mt := (fun _ => none,.num 0,.num 0)) rfl hls good.1 good.2 (by simp [MeetOk,ArgOk,Offers.all])
  rw [hs]; rfl

/-- The words of the parameters that the kernel loads: bytes, how many and the address. -/
def words : List (Nat × Nat × Nat) := [(1,1,262146),(1,2,262144),(4,1,262152),(4,1,262148),(4,1,1048580),(4,1,3407872),(4,1,3670016),
  (1,2,3932168),(4,1,3932164),(4,1,3932160),(1,2,4194312),(4,1,4194308),(4,1,4194304),(8,1,5505024)]

set_option maxRecDepth 100000 in
theorem slotted : words.all (fun x => Warp.slotAt 262144 program x.1 x.2.1 x.2.2) = true := by by_reduction

theorem passed {k a : Nat} {ds : List Nat} (mem : words.contains (k,ds.length,a)) : Can Eₜ s (fetch k ds a) := by
  have at_ : Warp.slotAt 262144 program k ds.length a = true := List.all_eq_true.mp slotted (k,ds.length,a) (List.contains_iff_mem.mp mem)
  exact Barriers.Operands.load rfl (Warp.slotAt.footprint at_)

end Lachesis.Fp4
