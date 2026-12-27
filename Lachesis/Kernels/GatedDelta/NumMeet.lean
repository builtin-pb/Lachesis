import Kernels.GatedDelta.NumLane
import Kernels.GatedDelta.NumRan

/-! # What a warp's lanes compute together

`Hears x y q`: what the action `x` was told of lane `q` is what `y` offered. With it an MMA of the warp is a `Product`
of the numbers that the lanes held. -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (bf16 f32)

/-- Element `n` of 16 bits of the numbers `l`, each of 32 bits. -/
theorem offer_bits {l : List Nat} {r h : Nat} (hr : r < l.length) (hh : h < 2) : bits (syncOffer l) (32*r+16*h) 16 = bits (l.getD r 0) (16*h) 16 := by
  have e : syncOffer l = (l.map (bits · 0 32)).foldr (fun w acc => w + 2^32 * acc) 0 := by unfold syncOffer; rw [List.foldr_map]
  have p := packed (K := 32) (ws := l.map (bits · 0 32)) (by
    intro w hw; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw; exact Nat.mod_lt _ (by decide)) (i := r) (w := bits (l.getD r 0) 0 32) (by simp [hr])
  rw [← e] at p
  have cut (x a : Nat) : bits x (a+16*h) 16 = bits (bits x a 32) (16*h) 16 := bits_half hh
  rw [cut,p]
  have := cut (l.getD r 0) 0
  rw [Nat.zero_add] at this
  exact this.symm

/-- The element `x` of row `g` of a matrix whose rows lie in the lanes four by four: in the registers `r` of the files `F`, eight in each. -/
def tileAt (F : Nat → Nat → Nat) (r : Nat → Nat) (g x : Nat) : Nat := bits (F (4*g + x%8/2) (r (x/8))) (16*(x%2)) 16

theorem mma_product {e : Env Nat Loc} {width : Nat} (hw : width = 8 ∨ width = 16) {ab cs : List Nat} {F : Nat → Nat → Nat} {u : Told} {v : Pick} {ws : List Nat} {C : Nat → Nat}
    (la : ab.length = width/4 + width/8) (lc : cs.length = 4)
    (hear : ∀ q : Fin 32, ∃ s, u.ins q = some ⟨s,syncOffer (ab.map (F q))⟩)
    (h : syncWords e width (cs.map C) u v = some ws) {j : Nat} (hj : j < 4) :
    ∃ w, ws[j]? = some w ∧ Product (.sync 16) width 1 (tileAt F (fun x => ab.getD (2*x + j/2) 0) (e.lane/4))
      (tileAt F (fun x => ab.getD (width/4 + x) 0) (2*(e.lane%4) + j%2)) (bits (C (cs.getD j 0)) 0 32) w := by
  have hl := e.lane.isLt
  -- a half of a lane's register
  have half (r g t : Nat) (hr : r < ab.length) (hg : g < 8) (ht : t < 8) :
      (if hq : 4*g+t/2 < 32 then (u.ins ⟨_,hq⟩).bind fun o => pure (bits o.arg (32*r+16*(t%2)) 16) else none) = some (bits (F (4*g+t/2) (ab.getD r 0)) (16*(t%2)) 16) := by
    rw [dite_eq_left (show 4*g+t/2 < 32 by omega)]
    obtain ⟨s,hs⟩ := hear ⟨4*g+t/2,by omega⟩
    rw [hs,Option.bind_some,Option.pure_def,offer_bits (by simpa using hr) (Nat.mod_lt _ (by decide))]
    simp [List.getD_eq_getElem?_getD,hr]
  have line (r : Nat → Nat) (g : Nat) (hr : ∀ x < width, r (x/8) < ab.length) (hg : g < 8) :
      (do let hs ← (List.range (width*16/16)).mapM fun x => (if hq : 4*g+x%8/2 < 32 then (u.ins ⟨_,hq⟩).bind fun o => pure (bits o.arg (32*r (x/8)+16*(x%8%2)) 16) else none)
          pure fun x => bits (hs.foldr (fun h a => h + 2^16*a) 0) (16*x) 16) =
        some fun x => bits (((List.range width).map (tileAt F (fun x => ab.getD (r x) 0) g)).foldr (fun h a => h + 2^16*a) 0) (16*x) 16 := by
    rw [Nat.mul_div_cancel _ (by decide),mapM_all (g := tileAt F (fun x => ab.getD (r x) 0) g)]
    · rfl
    · intro x hx
      have hx := List.mem_range.mp hx
      rw [half _ _ _ (hr x hx) hg (Nat.mod_lt _ (by decide)),show x%8%2 = x%2 by omega]; rfl
  have get (g : Nat → Nat) (hg : ∀ x, g x < 2^16) : ((List.range width).map fun x => bits (((List.range width).map g).foldr (fun h a => h + 2^16*a) 0) (16*x) 16) = (List.range width).map g := by
    refine List.map_congr_left fun x hx => ?_
    exact packed (fun w hw => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw; exact hg _) (by simp [List.mem_range.mp hx])
  have small (r : Nat → Nat) (g x : Nat) : tileAt F r g x < 2^16 := Nat.mod_lt _ (by decide)
  have acc : ((cs.map C).flatMap fun y => (List.range 1).map fun j => bits y (32*j) 32) = cs.map fun r => bits (C r) 0 32 := by
    simp only [List.flatMap_map,List.range_one,List.map_cons,List.map_nil,Nat.mul_zero]
    exact List.map_eq_flatMap.symm
  have outs : mmaSyncOuts e 16 (syncKey width) (Numerics.dot (syncKey width) Numerics.blackwell [] []) (cs.map C) u.ins =
      some ((List.range 4).map fun j => Numerics.dot (syncKey width) Numerics.blackwell [] []
        ⟨(List.range width).map (tileAt F (fun x => ab.getD (2*x + j/2) 0) (e.lane/4)),by simp; rfl⟩
        ⟨(List.range width).map (tileAt F (fun x => ab.getD (width/4 + x) 0) (2*(e.lane%4) + j%2)),by simp; rfl⟩ (bits (C (cs.getD j 0)) 0 32)) := by
    unfold mmaSyncOuts
    refine (mapM_all (l := [((0,0),0),((0,1),1),((1,0),2),((1,1),3)]) (g := fun x => Numerics.dot (syncKey width) Numerics.blackwell [] []
        ⟨(List.range width).map (tileAt F (fun y => ab.getD (2*y + x.2/2) 0) (e.lane/4)),by simp; rfl⟩
        ⟨(List.range width).map (tileAt F (fun y => ab.getD (width/4 + y) 0) (2*(e.lane%4) + x.2%2)),by simp; rfl⟩ (bits (C (cs.getD x.2 0)) 0 32)) ?_).trans rfl
    rintro ⟨⟨m,h⟩,i⟩ hx
    have ex : m = i/2 ∧ h = i%2 ∧ i < 4 := by simp at hx; omega
    obtain ⟨rfl,rfl,hi⟩ := ex
    have la := line (fun y => 2*y + i/2) (e.lane/4) (fun x hx => by rcases hw with rfl | rfl <;> omega) (by omega)
    have lb := line (fun y => width/4 + y) (2*(e.lane%4) + i%2) (fun x hx => by rcases hw with rfl | rfl <;> omega) (by omega)
    have r1 : (matrixCoord e.lane 2 false (i/2) (i%2)).1 = 8*(i/2) + e.lane/4 := by
      unfold matrixCoord; simp
    have r2 : (matrixCoord e.lane 2 false (i/2) (i%2)).2 = 2*(2*(e.lane%4) + i%2) := by
      unfold matrixCoord; simp
    have w1 : 16*width*16/(512*2) = width/4 := by rcases hw with rfl | rfl <;> rfl
    have ka : (syncKey width).a.bits = 16 := rfl
    have kd : (syncKey width).d.bits = 32 := rfl
    have kk : (syncKey width).k = width := rfl
    have q1 : (8*(i/2) + e.lane/4) % 8 = e.lane/4 := by omega
    have q2 : (8*(i/2) + e.lane/4) / 8 = i/2 := by omega
    have q3 : 2*(2*(e.lane.val%4) + i%2) / 2 = 2*(e.lane%4) + i%2 := by omega
    simp only [ka,kd,kk,r1,r2,q1,q2,q3,Nat.reduceDiv,Nat.reduceMul,Nat.max_eq_left (show 16 ≤ 32 by decide),Nat.max_self,w1]
    simp only [Option.bind_eq_bind,Option.pure_def] at la lb ⊢
    rw [la,Option.bind_some,lb,Option.bind_some]
    simp only [get _ (small _ _),acc]
    rw [show (cs.map fun r => bits (C r) 0 32).getD i 0 = bits (C (cs.getD i 0)) 0 32 by simp [List.getD_eq_getElem?_getD,lc,hi]]
  unfold syncWords at h
  dsimp only at h
  rw [outs,Option.map_some,Option.some.injEq] at h
  subst h
  refine ⟨_,by simp only [List.getElem?_map,List.getElem?_zipIdx,List.getElem?_range hj,Option.map_some,Nat.zero_add]; rfl,?_⟩
  refine ⟨fun n => if n = 0 then bits (C (cs.getD j 0)) 0 32 else _,rfl,rfl,fun n hn => ?_⟩
  obtain rfl : n = 0 := by omega
  refine ⟨Nat.mod_lt _ (by decide),fun v hv => ?_⟩
  simp only [Nat.mul_zero,Nat.zero_add,↓reduceIte] at hv
  have hv : Numerics.dot (syncKey width) Numerics.blackwell [] [] _ _ _ = some v := hv
  have lt := dot_lt (K := syncKey width) (.inl rfl) (Nat.mod_lt _ (by decide)) hv
  simp only [Nat.zero_add,Nat.one_ne_zero,↓reduceIte]
  exact (congrArg (fun o => Option.getD o _ % 2^32) hv).trans (Nat.mod_eq_of_lt lt)

/-- What a warp's lanes are told of each other: the lane `q` is told what the lane of `y` offered. -/
def Hears (x y : Tree.Item) (q : Fin 32) : Prop := ∀ {l : Loc} {o : Offer} {ins : Offers}, Ev.meet l o ins ∈ y.recd.own.flatten → x.told.ins q = some o

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.mma_product
