import Kernels.DeepSeekRouter.Cluster.Ownership

/-! # Identifying the word written by a tile-loop instruction -/

namespace Lachesis.Router.Cluster
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {k : KLaunch}
    {i stage l val : Nat} {sem : Strength Wr} {ls : List Location} {r : Record}

theorem pad_row (t : S.Thread) (k : KLaunch) (p n : Nat) (size : n = 1 ∨ n = 4) :
    (pad t k p n).own = [(List.range n).map (fun j =>
      .acc ⟨arrayBytes (S := S) k t .tokenAt (4*(p+j)) 4,.write .weak 0xffffffff⟩)] := by
  rcases size with rfl|rfl <;> rfl

theorem pad_written {p n : Nat} (size : n = 1 ∨ n = 4)
    (hit : ((pad t k p n).own[stage]?).bind (·[l]?) = some (.acc ⟨ls,.write sem val⟩)) :
    stage = 0 ∧ sem = .weak ∧ l < n ∧
      ls = arrayBytes (S := S) k t .tokenAt (4*(p+l)) 4 ∧ val = 0xffffffff := by
  rw [pad_row t k p n size] at hit
  cases stage with
  | succ a => simp at hit
  | zero =>
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,
      Option.map_eq_some_iff,Ev.acc.injEq,Access.mk.injEq,Op.write.injEq] at hit
    obtain ⟨j,hj,rfl,rfl,rfl⟩ := hit
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.length_range] at hl
    rw [List.getElem?_range hl] at hj
    cases hj
    exact ⟨rfl,rfl,hl,rfl,rfl⟩

namespace Trace
variable {V : Values A.ℓ} {weight : Nat → Nat} {R : Trace t V weight}

def Store (R : Trace t V weight) (i l : Nat) (ls : List Location) (val : Nat) : Prop :=
  ∃ x idx, R.Origin i l x idx val ∧
    ls = arrayBytes (S := S) A.ℓ t x (x.width g * idx) (x.width g)

theorem tile_write (H : History g S A B) (ht : t.1.val = 1)
    (h : (i,r) ∈ emit t A.ℓ (upTo A.ℓ V.expert (tid t)) (count A.ℓ V.expert (tid t)) R.zs)
    (hit : (r.own[stage]?).bind (·[l]?) = some (.acc ⟨ls,.write sem val⟩)) :
    stage = 0 ∧ sem = .weak ∧ R.Store (g := g) i l ls val := by
  obtain ⟨op,hop,rfl⟩ := mem_emit.mp h
  have e := (limits H ht).2
  cases op with
  | batch j =>
    change ((writeVec [_] .weak 4 [tid t]).own[stage]?).bind (·[l]?) = _ at hit
    obtain ⟨a,rfl,c,hls,hv⟩ := one_written hit
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    subst val
    exact ⟨a,c,_,_,.batch hop,hls⟩
  | limit j =>
    let start := upTo A.ℓ V.expert (tid t)
    let count := Router.count A.ℓ V.expert (tid t)
    change ((writeVec [_] .weak 4 [tileStop A.ℓ start count j]).own[stage]?).bind (·[l]?) = _ at hit
    obtain ⟨a,rfl,c,hls,hv⟩ := one_written hit
    have bound := (V.hi_le (R.tile.valid _ hop).2).trans
      ((V.first_bound e).trans (padLimit H.contract))
    have small : tileStop A.ℓ start count j < 2^32 := by unfold tileStop start; omega
    rw [Nat.mod_eq_of_lt small] at hv
    subst val
    exact ⟨a,c,_,_,.limit hop,hls⟩
  | padding j p n =>
    have size := (R.tile.valid _ hop).2.1
    obtain ⟨a,c,hl,hls,rfl⟩ := pad_written (t := t) (k := A.ℓ) (p := p) size hit
    exact ⟨a,c,_,_,.pad hop hl,hls⟩

end Trace
end Lachesis.Router.Cluster
