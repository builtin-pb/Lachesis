import Kernels.DeepSeekRouter.Cluster.Ownership
import Kernels.DeepSeekRouter.Cluster.Early

/-! # The unique owning lane of each cell -/

namespace Lachesis.Router.Cluster
open Front

variable {g : Gate} {S : Launches} {A B : Launched}
    {t u : S.Thread} {V : Values A.ℓ} {weight : Nat → Nat}
    {R : Trace t V weight} {U : Trace u V weight}
    {i j l m p q v w : Nat} {x : Arr}

/-- Both lanes name the same launch, CTA and warp, hence use the
same leader in the underlying launch. -/
theorem sole_leader (H : History g S A B) (ht : t.1.val = 1) (hu : u.1.val = 1)
    (a : lastWarp t) (b : lastWarp u) (won : chosen t) (won' : chosen u) : t = u := by
  have cr : rank t = rank u := a.1.trans b.1.symm
  have cw : tid t / 32 = tid u / 32 := a.2.trans b.2.symm
  have cl : leader t = leader u := by
    unfold leader
    rw [second H ht,second H hu,cr,cw]
  have lane : tid t%32 = tid u%32 := won.symm.trans ((congrArg Fin.val cl).trans won')
  exact thread_ext (ht.trans hu.symm) cr (by change tid t = tid u; omega)

private theorem tile_before {e f z n : Nat}
    (lt : e < f) (live : z < tilesOf A.ℓ V.expert e) :
    upTo A.ℓ V.expert e + z < upTo A.ℓ V.expert f + n := by
  have := V.up_mono lt
  rw [V.up_succ] at this
  omega

private theorem same_tile {z n : Nat}
    (ht : t.1.val = 1) (hu : u.1.val = 1)
    (a : z%8 = rank t ∧ z < tilesOf A.ℓ V.expert (tid t))
    (b : n%8 = rank u ∧ n < tilesOf A.ℓ V.expert (tid u))
    (eq : upTo A.ℓ V.expert (tid t) + z = upTo A.ℓ V.expert (tid u) + n) : t = u := by
  rcases lt_trichotomy (tid t) (tid u) with h|h|h
  · exact ((tile_before (V := V) h a.2).ne eq).elim
  · rw [h] at eq
    obtain rfl := Nat.add_left_cancel eq
    exact thread_ext (ht.trans hu.symm) (a.1.symm.trans b.1) h
  · exact ((tile_before (V := V) h b.2).ne eq.symm).elim

private theorem inverse_ne_pad {n r : Nat} (c : Call g A B)
    (act : slot t < 8*rows A.ℓ) (ok : V.expert (slot t) < 256)
    (op : (j,.padding r q n) ∈ U.zs) (lane : m < n) :
    V.place (slot t) ≠ q+m := by
  intro eq
  obtain ⟨lo,hi⟩ := Trace.padding_range (R := U) op lane
  rw [← eq] at lo hi
  exact Trace.apart c (V.place_after _) (V.place_before act c.tokens.2 ok) lo hi

theorem Trace.Origin.writer (a : R.Origin i l x p v) (b : U.Origin j m x q w)
    (H : History g S A B) (ticket : Tickets A.ℓ V.expert V.ticket)
    (ht : t.1.val = 1) (hu : u.1.val = 1) (eq : p = q) : t = u := by
  have c := H.contract
  cases a with
  | weightStore => cases b; exact slot_inj H ht hu eq
  | forward => cases b; exact slot_inj H ht hu eq
  | padded last won =>
    cases b with
    | padded last' won' => exact sole_leader H ht hu last last' won won'
  | tiles last won =>
    cases b with
    | tiles last' won' => exact sole_leader H ht hu last last' won won'
  | inverse act ok =>
    cases b with
    | inverse act' ok' =>
      exact slot_inj H ht hu (V.inj c.tokens.2 (tile_pos c) ticket ⟨act,ok⟩ ⟨act',ok'⟩ eq)
    | pad op lane => exact (inverse_ne_pad (U := U) c act ok op lane eq).elim
  | batch op =>
    cases b with
    | batch op' =>
      exact same_tile (V := V) ht hu (R.tile.valid _ op) (U.tile.valid _ op') eq
  | limit op =>
    cases b with
    | limit op' =>
      exact same_tile (V := V) ht hu (R.tile.valid _ op) (U.tile.valid _ op') eq
  | pad op lane =>
    cases b with
    | inverse act ok => exact (inverse_ne_pad (U := R) c act ok op lane eq.symm).elim
    | pad op' lane' =>
      have idx := congrArg (fun x => x / Router.tile A.ℓ) eq
      rw [Trace.padding_tile (R := R) (tile_pos c) op lane,
          Trace.padding_tile (R := U) (tile_pos c) op' lane'] at idx
      exact same_tile (V := V) ht hu (R.tile.valid _ op).1 (U.tile.valid _ op').1 idx

end Lachesis.Router.Cluster
