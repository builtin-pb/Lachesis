import Kernels.FA4Backward.Post.Bank

/-!
# Matching the postprocess stores and reloads

The thread that reads one accumulator row scatters sixteen vectors.
The thread gathering vector `i` in that row has local id
`16 * (row % 8) + i`. This describes addresses. In particular it does
not require a guarded reload from a padded KV row to execute.
-/

namespace Lachesis.Backward.Post
open Front Setup

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {S : Launches} {D : Setup S} {x : Grad} {t u : S.Thread}
  {i j k l p q : Nat} {z : Place}

/-! ## Each vector has one slot on either side of the barrier -/

namespace Active
variable (h : Active D x t)
include h

theorem scatter_range (hi : i < 16) :
    1024 ≤ scatter x t i ∧ scatter x t i + 16 ≤ 33792 ∧ scatter x t i % 16 = 0 := by
  rw [scatter_eq]
  exact bank_range h.bounds.1 hi

theorem gather_range (hj : j < 16) :
    1024 ≤ gather t j ∧ gather t j + 16 ≤ 33792 ∧ gather t j % 16 = 0 :=
  bank_range (h.row_lt hj) (Nat.mod_lt _ (by decide))

theorem scatter_gather (hu : Active D x u) (hi : i < 16) (hj : j < 16) :
    scatter x t i = gather u j ↔ tid t = row u j ∧ i = tid u%16 := by
  rw [scatter_eq,gather]
  exact bank_eq h.bounds.1 (hu.row_lt hj) hi (Nat.mod_lt _ (by decide))

theorem scatter_inj (hu : Active D x u) (hi : i < 16) (hj : j < 16)
    (meet : ¬Apart (scatter x t i) 16 (scatter x u j) 16) :
    tid t = tid u ∧ i = j := by
  rw [scatter_eq,scatter_eq] at meet
  exact bank_overlap h.bounds.1 hu.bounds.1 hi hj meet

theorem gather_inj (hu : Active D x u) (hi : i < 16) (hj : j < 16)
    (meet : ¬Apart (gather t i) 16 (gather u j) 16) :
    tid t = tid u ∧ i = j := by
  obtain ⟨r,c⟩ := bank_overlap (h.row_lt hi) (hu.row_lt hj)
    (Nat.mod_lt (tid t) (by decide : 0 < 16)) (Nat.mod_lt (tid u) (by decide : 0 < 16)) meet
  have ht := h.bounds.1
  have hv := hu.bounds.1
  unfold row at r
  omega

/-- The scatter slot is the same pair of input loads as in
`source_thread`, including on Q where the last sixteen load displacements
fill the other half of the row. -/
theorem gather_source (hj : j < 16) :
    ∃! u : S.Thread, u.1.val = t.1.val ∧ block u = block t ∧ Active D x u ∧
      scatter x u (tid t%16) = gather t j := by
  obtain ⟨u,⟨hu,hb,ht,active,_⟩,_⟩ := h.source_thread hj
  have small := Nat.mod_lt (tid t) (by decide : 0 < 16)
  refine ⟨u,⟨hu,hb,active,(active.scatter_gather h small hj).mpr ⟨ht,rfl⟩⟩,?_⟩
  rintro v ⟨hv,bc,ok,eq⟩
  have same := ((ok.scatter_gather h small hj).mp eq).1
  exact Setup.thread_ext (hv.trans hu.symm) (bc.trans hb.symm) (same.trans ht.symm)

theorem scatter_target (hi : i < 16) :
    ∃! u : S.Thread, u.1.val = t.1.val ∧ block u = block t ∧ Active D x u ∧
      scatter x t i = gather u (tid t/8) := by
  have nt : (job t).ℓ.nthreads = 128 := by
    cases x with
    | q => rw [D.dq t h.launch,KLaunch.nthreads,D.inv.dq.shape.2.1]; rfl
    | k => rw [D.dk t h.launch,KLaunch.nthreads,D.inv.dk.shape.2.1]; rfl
    | v => rw [D.dv t h.launch,KLaunch.nthreads,D.inv.dv.shape.2.1]; rfl
  have small : 16*(tid t%8)+i < (job t).ℓ.nthreads := by rw [nt]; omega
  let u : S.Thread := ⟨t.1,t.2.1,⟨_,small⟩⟩
  have hu : Active D x u := ⟨h.launch⟩
  have ht := h.bounds.1
  have hj : tid t/8 < 16 := by omega
  have idx : tid u = 16*(tid t%8)+i := rfl
  refine ⟨u,⟨rfl,rfl,hu,(h.scatter_gather hu hi hj).mpr ?_⟩,?_⟩
  · unfold row
    omega
  rintro v ⟨hv,hb,ok,eq⟩
  obtain ⟨a,b⟩ := (h.scatter_gather ok hi hj).mp eq
  unfold row at a
  exact Setup.thread_ext (u := v) (v := u) hv hb (by omega)

end Active

/-! ## Shared locations of the decoded kernels -/

def sharedName : String := "__dynamic_shmem__0"

def sharedWord (t : S.Thread) (p i : Nat) : List Place :=
  (List.range 4).map fun b =>
    (some t.1.val,.byte sharedName (some (block t,none)) (p-1024+i*4+b))

def sharedVec (t : S.Thread) (p : Nat) : List (List Place) :=
  (List.range 4).map (sharedWord t p)

theorem shared_word (t : S.Thread) (p : Nat) (hi : i < 4) :
    (sharedVec t p)[i]? = some (sharedWord t p i) := by
  rw [sharedVec,List.getElem?_map,List.getElem?_range hi]; rfl

theorem shared_mem :
    z ∈ sharedWord t p k ↔ ∃ b < 4, (some t.1.val,
      Loc.byte sharedName (some (block t,none)) (p-1024+k*4+b)) = z := by
  simp only [sharedWord,List.mem_map,List.mem_range]

theorem shared_lone (hz : z ∈ sharedWord t p k) :
    (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone z := by
  obtain ⟨_,_,rfl⟩ := shared_mem.mp hz
  infer_instance

theorem shared_overlap (hp : 1024 ≤ p) (hq : 1024 ≤ q)
    (ap : p%16 = 0) (aq : q%16 = 0) (hk : k < 4) (hl : l < 4)
    (a : z ∈ sharedWord t p k) (b : z ∈ sharedWord u q l) :
    t.1.val = u.1.val ∧ block t = block u ∧ p = q ∧ k = l := by
  obtain ⟨v,hv,rfl⟩ := shared_mem.mp a
  obtain ⟨w,hw,eq⟩ := shared_mem.mp b
  obtain ⟨launch,names⟩ := Prod.mk.inj eq
  obtain ⟨_,place,off⟩ := Loc.byte.inj names
  have cta := (Prod.mk.inj (Option.some.inj place)).1
  have same : p = q := by omega
  exact ⟨(Option.some.inj launch).symm,cta.symm,same,by omega⟩

private theorem locate_shared (t : S.Thread) (al p : Nat) :
    (S.prog.env t).locate (.sp .shared) al p =
      ((job t).ℓ.locate (job t).d (block t) (tid t) (.sp .shared) al p).map
        (fun l => (some t.1.val,l)) := by
  obtain ⟨κ,c,a⟩ := t
  simp only [Launches.prog]
  split <;> rfl

namespace Active
variable (h : Active D x t)
include h

theorem shared_vars :
    (((job t).d.vars (job t).ℓ.dyn).vars.filter (·.space == .shared)) =
      [⟨sharedName,.shared,1024,32768,1024,[]⟩] := by
  cases x with
  | q => rw [D.dq t h.launch,D.inv.dq.shape.2.2.2,D.entries.2.2.1] <;> rfl
  | k => rw [D.dk t h.launch,D.inv.dk.shape.2.2.2,D.entries.2.2.2.1] <;> rfl
  | v => rw [D.dv t h.launch,D.inv.dv.shape.2.2.2,D.entries.2.2.2.2] <;> rfl

theorem shared_byte {al : Nat} (lo : 1024 ≤ p) (up : p < 33792)
    (align : (p-1024)%al = 0) (base : 1024%al = 0) :
    (S.prog.env t).locate (.sp .shared) al p =
      some (some t.1.val,.byte sharedName (some (block t,none)) (p-1024)) := by
  have other : t.1.val ≠ 1 := by rw [h.launch]; cases x <;> decide
  have rank := (D.single_rank t other).1
  have bound : p < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
  rw [locate_shared]
  simp only [KLaunch.locate,Vars.locateIn,rank,Nat.div_eq_of_lt bound,Nat.mod_eq_of_lt bound,
    ↓reduceIte,Vars.locate,h.shared_vars]
  simp [lo,up,align,base]

theorem shared_elems (lo : 1024 ≤ p) (up : p+16 ≤ 33792) (align : p%16 = 0) :
    (S.prog.env t).elems (.sp .shared) 4 4 p = some (sharedVec t p) := by
  have loc := h.shared_byte lo (by omega) (by omega : (p-1024)%16 = 0) rfl
  simp only [Env.elems,show (4:Nat)*4 = 16 from rfl,loc,Option.isSome_some,guard,↓reduceIte,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some,sharedVec,sharedWord]
  refine mapM_some fun i hi => mapM_some fun b hb => ?_
  have := List.mem_range.mp hi
  have := List.mem_range.mp hb
  have byte := h.shared_byte (p := p+i*4+b) (by omega) (by omega) (Nat.mod_one _) rfl
  rw [show p+i*4+b-1024 = p-1024+i*4+b by omega] at byte
  exact byte

theorem scatter_elems (hi : i < 16) :
    (S.prog.env t).elems (.sp .shared) 4 4 (scatter x t i) = some (sharedVec t (scatter x t i)) := by
  obtain ⟨lo,up,al⟩ := h.scatter_range hi
  exact h.shared_elems lo up al

theorem gather_elems (hj : j < 16) :
    (S.prog.env t).elems (.sp .shared) 4 4 (gather t j) = some (sharedVec t (gather t j)) := by
  obtain ⟨lo,up,al⟩ := h.gather_range hj
  exact h.shared_elems lo up al

/-! ## Word by word across the barrier -/

theorem scatter_overlap (hu : Active D x u) (hi : i < 16) (hj : j < 16)
    (hk : k < 4) (hl : l < 4) (a : z ∈ sharedWord t (scatter x t i) k)
    (b : z ∈ sharedWord u (scatter x u j) l) : t = u ∧ i = j ∧ k = l := by
  obtain ⟨lo,_,al⟩ := h.scatter_range hi
  obtain ⟨lo',_,al'⟩ := hu.scatter_range hj
  obtain ⟨launch,cta,eq,slot⟩ := shared_overlap lo lo' al al' hk hl a b
  obtain ⟨thread,idx⟩ := h.scatter_inj hu hi hj (by rw [eq]; unfold Apart; omega)
  exact ⟨Setup.thread_ext launch cta thread,idx,slot⟩

theorem shared_match (hu : Active D x u) (hi : i < 16) (hj : j < 16)
    (hk : k < 4) (hl : l < 4) (a : z ∈ sharedWord t (scatter x t i) k)
    (b : z ∈ sharedWord u (gather u j) l) :
    t.1.val = u.1.val ∧ block t = block u ∧ tid t = row u j ∧ i = tid u%16 ∧ k = l := by
  obtain ⟨lo,_,al⟩ := h.scatter_range hi
  obtain ⟨lo',_,al'⟩ := hu.gather_range hj
  obtain ⟨launch,cta,eq,slot⟩ := shared_overlap lo lo' al al' hk hl a b
  obtain ⟨thread,idx⟩ := (h.scatter_gather hu hi hj).mp eq
  exact ⟨launch,cta,thread,idx,slot⟩

/-- Register `4*(tid t%16)+k` of the source thread converts the two
FP32 words supplying element `k` of this reload. -/
theorem gather_lane (hj : j < 16) :
    ∃ u : S.Thread, u.1.val = t.1.val ∧ block u = block t ∧ Active D x u ∧ tid u = row t j ∧
      sharedVec u (scatter x u (tid t%16)) = sharedVec t (gather t j) ∧
      ∀ k < 4, ∀ b < 2,
        let d := 4*(tid t%16)+k
        d < 64 ∧ accumulator D.c (cell D x t (row t j) (column t+(2*k+b))) =
          source D x u (d/2) + (d%2)*8 + 4*b := by
  obtain ⟨u,⟨hu,hb,ht,active,words⟩,_⟩ := h.source_thread hj
  refine ⟨u,hu,hb,active,ht,?_,?_⟩
  · have small := Nat.mod_lt (tid t) (by decide : 0 < 16)
    rw [(active.scatter_gather h small hj).mpr ⟨ht,rfl⟩]
    unfold sharedVec
    apply List.map_congr_left
    intro i _
    unfold sharedWord
    rw [hu,hb]
  intro k hk b hsmall d
  obtain ⟨_,word⟩ := words (2*k+b) (by omega)
  rw [word,show 2*(tid t%16)+(2*k+b)/4 = d/2 by unfold d; omega]
  unfold d
  omega

end Active
end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.Active.gather_source
#print axioms Lachesis.Backward.Post.Active.scatter_target
#print axioms Lachesis.Backward.Post.Active.scatter_elems
#print axioms Lachesis.Backward.Post.Active.gather_elems
#print axioms Lachesis.Backward.Post.Active.scatter_overlap
#print axioms Lachesis.Backward.Post.Active.shared_match
#print axioms Lachesis.Backward.Post.Active.gather_lane
