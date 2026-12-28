import Kernels.FA4SplitContext.W15Sound
import Kernels.FA4SplitContext.PrepareArea

/-! # No scheduler-warp access to a partial slot -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Location} {x : Buffer} {i j b k n : Nat}
  {y : Ev Location}

theorem word_fp (fit : 4*b+4 ≤ c.bytes x) {op}
    (ev : H.X.ev w = .own t (t,i) k (.acc ⟨Tile.words c p.ℓ x b,op⟩)) :
    H.X.fp w = (arrayBytes c p.ℓ x (4*b) 4).map (none,·) := by
  rw [fp_own ev]
  exact H.heap_names (i:=1) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes x fit))

theorem word_byte (fit : 4*b+4 ≤ c.bytes x) {op}
    (ev : H.X.ev w = .own t (t,i) k (.acc ⟨Tile.words c p.ℓ x b,op⟩))
    (hit : H.X.In w l) :
    ∃ j < 4, AtByte f.ℓ (c.base x + 4*b + j) l := by
  rw [In,word_fp fit ev] at hit
  obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hit
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have small := List.mem_range.mp hj
  refine ⟨j,small,_,?_,rfl⟩
  rw [Nat.add_assoc]
  simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc x (4*b+j) (by omega)


theorem Effect.heap {step : Prepare.Entry Location} (h : Effect c p t step y) (ht : t.1.val=1)
    (ev : H.X.ev w = .own t (t,i) k y)
    (hit : H.X.In w l) (sp : H.X.space l = .global) :
    (∃ x b v, (x = .cuQ ∨ x = .counts) ∧ 4*b+4 ≤ c.bytes x ∧
      H.X.ev w = .own t (t,i) k
        (.acc ⟨Tile.words c p.ℓ x b,.read .weak .ret (.num v)⟩)) ∨
    ∃ n, H.X.ev w = .own t (t,i) k (update c p (.num n)) := by
  cases h with
  | input which fit => exact .inl ⟨_,_,_,which,fit,ev⟩
  | inc => exact .inr ⟨_,ev⟩
  | quiet fp _ => simp [In,fp_own ev,fp] at hit
  | @arg j o k n fit =>
    rw [In,fp_own ev] at hit
    obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hit
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
    have hs := H.param_space _ (parameter H ht fit) (o+q)
    cases hs.symm.trans sp
  | wait | arrive | receive | store =>
    try unfold publishAt at ev
    rw [In,shared_fp ev] at hit
    obtain ⟨_,_,rfl⟩ := shared_byte hit
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches] at sp
    cases sp

  | warp _ fp | bar fp =>
    rw [In,fp_own ev,fp] at hit
    simp [History.meet,History.bar] at hit
    subst l
    simp only [H.graph.space,Launches.prog,Option.bind_some,ht,H.launches] at sp
    cases sp
  | adj =>
    rw [In,fp_own ev] at hit
    obtain rfl : l = (some 1,Loc.wg t.2.1.val (t.2.2.val/128)) := List.mem_singleton.mp hit
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches] at sp
    cases sp

variable (F : Frame H) (D : Domains H) (G : Setup H) (ht : t.1.val=1)
  (warp : t.2.2.val/32 = 15) (pres : H.Present t) (who : H.X.thOf w = some t)
include F D G ht warp pres who

theorem heap (hit : H.X.In w l) (sp : H.X.space l = .global) :
    H.X.Plain w ∧ H.X.proxy w ≠ .tensormap := by
  obtain ⟨_,_,_,ev,_,effect⟩ := observe F D G ht warp pres who
  rcases effect.heap ht ev hit sp with ⟨_,_,_,_,_,h⟩|⟨_,h⟩ <;>
    exact ⟨by simp [Plain,tcgen05,issueOf,h,update],by simp [proxy,h,update]⟩

theorem reads (hit : H.X.In w l) (hj : j < c.bytes x)
    (at_ : AtByte f.ℓ (c.base x+j) l) :
    x ∈ [Buffer.cuQ,.counts,.counter] ∧
      (x = .counts → ∃ z, H.X.rf z l w ∧ ¬H.X.IsInit z ∧ H.X.ctaOf z = (0,0)) := by

  obtain ⟨_,_,_,ev,_,effect⟩ := observe F D G ht warp pres who
  have sp : H.X.space l = .global := by
    obtain ⟨_,_,rfl⟩ := at_
    rw [H.graph.space]; rfl
  rcases effect.heap ht ev hit sp with ⟨y,d,_,which,fit,h⟩|⟨_,h⟩
  · obtain ⟨u,hu,loc⟩ := word_byte fit h hit
    rw [Nat.add_assoc] at loc
    have eq := (at_.same H.contract hj (show 4*d+u < c.bytes y by omega) loc).1
    subst y
    constructor
    · rcases which with rfl | rfl <;> simp
    intro eq
    subst x
    change 4*d+4 ≤ 4*c.batch at fit
    exact (count_value F D ht (by omega) h).2 _ hit
  unfold update at h
  obtain ⟨u,hu,loc⟩ := word_byte (x:=.counter) (b:=0) le_rfl h hit
  rw [Nat.add_zero] at loc
  obtain rfl := (at_.same H.contract hj (show u < c.bytes .counter from hu) loc).1
  simp

theorem confined (wr : H.X.Writes w) (hit : H.X.In w l) (sp : H.X.space l = .global) :
    ∃ j < c.bytes .counter, AtByte f.ℓ (c.base .counter+j) l ∧ (H.X.ctaOf w).1 = 1 ∧
      (H.X.wv w).obj = false := by
  obtain ⟨_,_,_,ev,_,effect⟩ := observe F D G ht warp pres who
  rcases effect.heap ht ev hit sp with ⟨_,_,_,_,_,h⟩|⟨_,h⟩
  · simp [Writes,acc?,h,Op.writes] at wr

  unfold update at h
  obtain ⟨u,hu,loc⟩ := word_byte (x:=.counter) (b:=0) le_rfl h hit
  rw [Nat.add_zero] at loc
  exact ⟨_,hu,loc,by rw [ctaOf_own h,H.cta_location,ht],by rw [wv,acc?,h]; rfl⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.reads
#print axioms Lachesis.FA4SplitContext.W15.confined
