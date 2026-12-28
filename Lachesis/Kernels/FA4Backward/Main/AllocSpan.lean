import Kernels.FA4Backward.Main.Peer
import Proofs.Kit.Matrix.Cells
import Proofs.Kit.Rename

/-! # The pair's allocator and its 512-column spans

The two CTAs see a common allocator and a common hand-over byte.
For a successful full-width span the base must be zero modulo 2^32.
As in FA4Causal.RulesMeet, three corners suffice to prove this even
when the address arithmetic wraps. The grant covers both rectangles
in rank order. Each deallocation covers its own rectangle.
-/

namespace Lachesis.Backward.Main
open Front Setup

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread}

/-- Both the allocation and the packed inputs name cells in the issuing launch. -/
theorem launch_span (t : S.Thread) (a m n : Nat) :
    (S.prog.env t).span a m n =
      (((job t).ℓ.env (job t).d (block t) (tid t)).span a m n).map
        (List.map (some t.1.val,·)) := by
  obtain ⟨k,c,i⟩ := t
  simp only [Launches.prog]
  split <;> exact Rename.span (fun l => (some k.val,l)) none
    (S.launches[k].ℓ.env S.launches[k].d c i) a m n

namespace Alloc

def word (c : Nat) : Place := (some 1,.alloc (c-c%2) 2)
def hand (c : Nat) : Place := (some 1,.hand (c-c%2))
def cells (c : Nat) : List Place := (rectangle c 0 128 512).map (some 1,·)

theorem mem_cells {c : Nat} {l : Place} :
    l ∈ cells c ↔ ∃ r < 128, ∃ j < 512, l = (some 1,.cell c r j) := by
  simp only [cells,List.mem_map,mem_rectangle,Nat.zero_add]
  constructor
  · rintro ⟨_,⟨r,hr,j,hj,rfl⟩,rfl⟩
    exact ⟨r,hr,j,hj,rfl⟩
  rintro ⟨r,hr,j,hj,rfl⟩
  exact ⟨_,⟨r,hr,j,hj,rfl⟩,rfl⟩

private theorem span_zero {ℓ : KLaunch} {d : KDecoded} {c i a : Nat} {xs : List Loc}
    (hs : (ℓ.env d c i).span a 128 512 = some xs) : a % 2^32 = 0 := by
  have key (r j : Nat) (hr : r < 128) (hj : j < 512) :
      tmemLane (tmemAt a r j) < 128 ∧ tmemCol (tmemAt a r j) < 512 := by
    unfold Env.span at hs
    obtain ⟨h1,h2⟩ := Front.mapM_getElem? hs
    have hm : tmemAt a r j ∈ (List.range 128).flatMap fun r => (List.range 512).map (tmemAt a r) :=
      List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hm
    have hi := h2 k
    rw [hk,Option.bind_some] at hi
    have lt : k < xs.length := by rw [h1]; exact (List.getElem?_eq_some_iff.mp hk).1
    rw [List.getElem?_eq_getElem lt] at hi
    change (d.vars ℓ.dyn).locateIn ℓ.clusters c i (.sp .tmem) 1 _ = _ at hi
    simp only [Vars.locateIn] at hi
    split at hi
    · assumption
    cases hi
  have h1 := key 0 0 (by decide) (by decide)
  have h2 := key 0 511 (by decide) (by decide)
  have h3 := key 127 0 (by decide) (by decide)
  unfold tmemAt tmemLane tmemCol at h1 h2 h3
  omega

private theorem whole (ℓ : KLaunch) (d : KDecoded) (c i a : Nat) :
    (ℓ.env d c i).span a 128 512 =
      if a % 2^32 = 0 then some (rectangle c 0 128 512) else none := by
  split
  · rw [← locate_span ℓ d c i le_rfl (by decide : 0+512 ≤ 512)]
    unfold Env.span
    rw [show tmemAt a = tmemAt 0 by funext r j; unfold tmemAt; omega]
  next bad =>
    cases h : (ℓ.env d c i).span a 128 512 with
    | none => rfl
    | some xs => exact (bad (span_zero h)).elim

end Alloc

namespace Active
variable (h : Active D t)
include h

theorem leads : (S.prog.env t).leads = decide (lane t = 0) := by
  have eq : (S.prog.env t).lanes = ((job t).ℓ.env (job t).d (block t) (tid t)).lanes := by
    obtain ⟨κ,c,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  have hi := (D.main_bounds t h.launch).1
  rw [KLaunch.env_lanes,h.threads,List.filter_eq_self.2 (by
    intro j hj
    rw [decide_eq_true_eq]
    have := List.mem_range.mp hj
    omega),sum_two_pow] at eq
  change (S.prog.env t).lanes = full at eq
  rw [Env.leads,eq,show (List.finRange 32).find? (fun k => full.testBit k.val) = some 0 by decide,
    Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,Option.some.injEq,Fin.ext_iff,Script.lane_val]
  exact eq_comm

private theorem paired : (job t).d.paired = true := by
  rw [D.main t h.launch,D.entries.2.1]; rfl

theorem allocator : (S.prog.env t).alloc = some (Alloc.word (block t)) := by
  have eq : (S.prog.env t).alloc =
      ((job t).ℓ.env (job t).d (block t) (tid t)).alloc.map
        (fun x => (some t.1.val,x)) := by
    obtain ⟨κ,c,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [eq]
  change (some (if (job t).d.paired then Loc.alloc (evenCta (job t).ℓ.clusters (block t)) 2
      else Loc.alloc (block t) 1)).map (fun x => (some t.1.val,x)) = _
  rw [h.paired,ite_eq_left rfl,D.main t h.launch,(D.main_even _).2,h.launch]
  rfl

theorem alloc_pair :
    ∃ p, (S.prog.env t).pair = some p ∧ p.hand = Alloc.hand (block t) ∧
      ∀ r j, p.peer (some 1,.cell (block t) r j) =
        some (some 1,.cell (block t-block t%2+(1-block t%2)) r j) := by
  have eq : (S.prog.env t).pair =
      ((job t).ℓ.env (job t).d (block t) (tid t)).pair.map fun p =>
        ⟨fun (o,l) => if o = some t.1.val then (p.peer l).map fun x => (some t.1.val,x)
          else none, (some t.1.val,p.hand)⟩ := by
    obtain ⟨κ,c,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  have raw : ((job t).ℓ.env (job t).d (block t) (tid t)).pair =
      some (pairOf (job t).ℓ.clusters (block t)) := by
    change (if (job t).d.paired then _ else _) = _
    rw [h.paired]; rfl
  rw [eq,raw,Option.map_some,D.main t h.launch,h.launch]
  exact ⟨_,rfl,by simp [pairOf,Alloc.hand,(D.main_even _).2],fun r j => by simp [pairOf,D.main_peer]⟩

theorem alloc_side : (S.prog.env t).side = block t%2 := by
  obtain ⟨p,hp,_⟩ := h.alloc_pair
  rw [Env.side,hp,h.rank_window]
  exact Nat.mod_mod _ _

theorem alloc_span (a : Nat) :
    (S.prog.env t).span a 128 512 =
      if a % 2^32 = 0 then some (Alloc.cells (block t)) else none := by
  rw [launch_span,Alloc.whole,h.launch]
  split <;> rfl

/-- Both issuers must have sides. Only rank zero maps the grant. -/
theorem alloc_sides :
    ∃ ss, (S.prog.env t).sides = some ss ∧ ∀ a, block t%2 = 0 →
      (ss.mapM fun s => ((S.prog.env t).span a 128 512).bind fun xs => xs.mapM s.tm) =
        if a % 2^32 = 0 then some [Alloc.cells (block t),Alloc.cells (block t+1)] else none := by
  obtain ⟨p,hp,_,peer⟩ := h.alloc_pair
  rw [Env.sides,hp,h.rank_window]
  refine ⟨_,rfl,fun a he => ?_⟩
  have same : (Alloc.cells (block t)).mapM p.peer = some (Alloc.cells (block t+1)) := by
    simp only [he,Nat.sub_zero] at peer
    unfold Alloc.cells rectangle
    simp only [List.map_flatMap,List.map_map]
    let ij := (List.range 128).flatMap fun r => (List.range 512).map (r,·)
    have eq (c : Nat) : ((List.range 128).flatMap fun r =>
        (List.range 512).map ((fun x => (some 1,x)) ∘ fun j => Loc.cell c r (0+j))) =
        ij.map fun x => (some 1,Loc.cell c x.1 (0+x.2)) := by
      simp only [ij,List.map_flatMap,List.map_map]; rfl
    rw [eq,eq,List.mapM_map]
    exact mapM_some fun x _ => peer x.1 (0+x.2)
  simp only [h.alloc_side,he,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,
    h.alloc_span,Option.bind_eq_bind,Option.pure_def,show ((1 : Nat) == 0) = false from rfl,
    beq_self_eq_true,Bool.false_eq_true,↓reduceIte]
  split <;> simp only [Option.bind_none,Option.bind_some,mapM_some_self,same]

end Active
end Lachesis.Backward.Main

#print axioms Lachesis.Backward.Main.Active.leads
#print axioms Lachesis.Backward.Main.Active.allocator
#print axioms Lachesis.Backward.Main.Active.alloc_sides
