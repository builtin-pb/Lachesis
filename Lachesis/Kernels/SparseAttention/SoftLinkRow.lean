import Kernels.SparseAttention.SoftLink

/-! # From the peer observations to the physical computation

The denominator and numerator each retain the warp that owns them.
In particular no equality between the two approximate scale factors
for a head is needed. -/

namespace Lachesis.SparseAttention.Soft.Links
open Front
variable {k : KLaunch} {d : KDecoded} {r g : Nat}
  {part : Nat → Nat → Nat → Tile} {last : Nat → Nat → Ending}
  {acc seed : Nat → Nat → Nat → Nat} {out : Nat → Nat → Nat} {j b h e : Nat}

private theorem finalWord {n v a : Nat} {f g : Nat → Nat} (p : Chain (n+1) f g a v) : v < 2^32 := by
  obtain ⟨s,_,hs,steps⟩ := p
  rw [← hs]
  exact (steps n (by omega)).1

/-- Only indices in the four sixteen-term products matter. -/
private theorem pvWords {f f' v : Nat → Nat} {a c : Nat}
    (p : Chain 4 f v a c) (agree : ∀ l < 64, f' l = f l) : Chain 4 f' v a c := by
  obtain ⟨s,hs,hc,steps⟩ := p
  refine ⟨s,hs,hc,fun i hi => ?_⟩
  have eq : (⟨(List.range 16).map (fun y => f' (16*i+y)),Numerics.operand_length⟩ :
      {xs : List Nat // xs.length = core.k}) =
      ⟨(List.range 16).map (fun y => f (16*i+y)),Numerics.operand_length⟩ := by
    exact Subtype.ext (List.map_congr_left fun y hy => agree _ (by have := List.mem_range.mp hy; omega))
  rw [eq]
  exact steps i hi

variable (L : Links k d r g part last acc seed out)
include L

theorem moves (hj : j < tiles k r) (hb : b < 2) (hh : h < 32) :
    (assemble part last acc out).moves j b = (part j b h).moves := by
  obtain ⟨v,hv,all⟩ := L.move j hj b hb h hh
  exact ((vote_any (pc := 526) (arg := fun l =>
    cmp ⟨false,false,true,false⟩ (part j b l).lane.change 0x40c00000) all).symm.trans hv.symm)

theorem update (hj : j < tiles k r) (hb : b < 2) (hh : h < 32) :
    Update k d r g false (assemble part last acc out) j b h := by
  obtain ⟨mask,facts⟩ := L.tile j hj b hb h hh
  have other : 1-b < 2 := by omega
  refine facts.update mask rfl rfl rfl rfl ?_ ?_ (L.moves hj hb hh)
  · intro l hl
    have c : 32*b+l < 64 := by omega
    have own := L.qk j hj b hb h hh _ c
    have sent := L.qk j hj (1-b) other h hh _ c
    rw [show (32*b+l)/32 = b by omega,show (32*b+l)%32 = l by omega] at own sent
    rw [ite_eq_left rfl] at own
    rw [ite_eq_right (show b ≠ 1-b by omega)] at sent
    refine ⟨own,?_⟩
    rw [component_peer (L.read j hj b hb h hh) hl (finalWord (n := 17) sent)]
    exact sent
  · obtain ⟨_,p⟩ := L.tile j hj (1-b) other h hh
    obtain ⟨_,_,_,_,_,_,mul⟩ := p.peak
    exact ((L.peak j hj b hb h hh).trans (Nat.mod_eq_of_lt (AluOp.gives_f32_lt mul))).symm

theorem product (hj : j < tiles k r) (hh : h < 32) (he : e < 512) :
    Product k d r false (assemble part last acc out) j h e := by
  have hb : e/128%2 < 2 := by omega
  dsimp only [Product]
  refine ⟨seed j h e,?_,pvWords (L.pv j hj h hh e he) ?_⟩
  · by_cases zero : j = 0
    · subst j
      exact L.first h hh e he
    rw [ite_eq_right zero,L.moves hj hb hh]
    cases yes : (part j (e/128%2) h).moves
    · exact L.keep j hj (by omega) h hh e he yes
    obtain ⟨_,facts⟩ := L.tile j hj _ hb h hh
    have moved := facts.move
    rw [ite_eq_left yes] at moved
    obtain ⟨_,_,_,factor⟩ := moved
    obtain ⟨x,p,groups,entries⟩ := L.scale j hj (by omega) _ hb h hh yes
      ((128*(e/256)+e%128)/32) (by omega)
    obtain ⟨input,scaled⟩ := entries e he rfl rfl
    have small : x (e%32) < 2^32 := by
      rw [input]
      exact finalWord (n := 3) (L.pv (j-1) (by omega) h hh e he)
    have step := groups.scalar (by omega : e%32 < 32) small factor.1
    rw [input,← scaled] at step
    exact step
  · intro l hl
    obtain ⟨_,facts⟩ := L.tile j hj (l/32) (by omega) h hh
    exact congrFun facts.pairs (l%32)

theorem finishLane (hb : b < 2) (hh : h < 32) :
    Finish k r (assemble part last acc out) b h := by
  obtain ⟨_,half,facts⟩ := L.finish b hb h hh
  refine facts.finish half rfl ?_ rfl ?_ rfl ?_ (L.output b hb h hh)
  · have end_lt : tiles k r - 1 < tiles k r := by have := two_le_tiles k r; omega
    obtain ⟨_,p⟩ := L.tile _ end_lt (1-b) (by omega) h hh
    obtain ⟨_,_,_,_,_,_,fma⟩ := p.sum
    have width : (part (tiles k r - 1) (1-b) h).lane.sum < 2^32 := by
      unfold Lane.sum
      split
      · decide
      · exact AluOp.gives_f32_lt fma
    exact ((L.sum b hb h hh).trans (Nat.mod_eq_of_lt width)).symm
  · obtain ⟨_,hv,all⟩ := L.live b hb h hh
    exact (vote_any (pc := 1201) (arg := fun l =>
      cmp ⟨true,false,true,true⟩ (last b l).den 0) all).symm.trans hv.symm
  · intro eq
    exact congrArg (fun b => (last b h).lse) eq.symm

theorem computes : Computes k d r g false (assemble part last acc out) :=
  ⟨fun _ hj _ hb _ hh => L.update hj hb hh,fun _ hj _ hh _ he => L.product hj hh he,
    fun _ hb _ hh => L.finishLane hb hh⟩

end Lachesis.SparseAttention.Soft.Links

#print axioms Lachesis.SparseAttention.Soft.Links.computes
