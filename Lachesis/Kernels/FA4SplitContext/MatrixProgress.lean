import Kernels.FA4SplitContext.SoftLink
import Kernels.FA4SplitContext.MatrixFinishNamed
import Kernels.FA4SplitContext.SoftHalt
import Kernels.FA4SplitContext.SoftRank

/-! # Progress from one instruction boundary to the next

Pending denotes a particular blocked access in the path. Reached
places all such accesses beyond the specified boundary and keeps the
warp meeting numbers at that boundary equal within each warp. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}

def Pending (σ : Stall c S p f a) (t : S.Thread) (xs : List (Entry Location)) (j : Nat) :=
  (startup c f t (t.2.2.val/32)).length ≤ j ∧ Prefix σ.H t xs j ∧
  ∃ n z, ∃ P : Combine.Path σ.H t xs z n, ∃ i b, σ.Waiting t b ∧ Combine.Point P i j ∧
    ∃ y, xs[j]?=some y ∧ ∃ r : Record, y.shape (meetings (xs.take j)) r ∧
      (σ.H.runs t)[i]?=some r ∧ ∃ k l : Nat, ∃ o : Access Location Empty .thread,
        σ.X.ev b = .own t (t,i) k (.acc o) ∧ (r.own[k]?).bind (·[l]?)=some (Ev.acc o) ∧
        o.op.blocks

structure Team (σ : Stall c S p f a) (group : S.Thread → Prop)
    (xs : S.Thread → List (Entry Location)) : Prop where
  rnd : σ.Round 1
  launch : ∀ ⦃t⦄, group t → t.1.val=1
  warp : ∀ ⦃t u : S.Thread⦄, group t → u.1.val=1 → u.2.1.val=t.2.1.val →
    u.2.2.val/32=t.2.2.val/32 → group u
  paths : ∀ ⦃t⦄, group t → ∃ n, Corr.Fix.FitsRun σ.H t (xs t) n

structure Reached (σ : Stall c S p f a) (group : S.Thread → Prop)
    (xs : S.Thread → List (Entry Location)) (lo : S.Thread → Nat) : Prop where
  bound : ∀ ⦃t⦄, group t → lo t ≤ (xs t).length
  aligned : ∀ ⦃t u : S.Thread⦄, group t → group u → t.2.1.val=u.2.1.val →
    t.2.2.val/32=u.2.2.val/32 →
    meetings ((xs t).take (lo t)) = meetings ((xs u).take (lo u))
  runs : ∀ ⦃t j⦄, group t → Pending σ t (xs t) j → lo t ≤ j

theorem Pending.lt (h : Pending σ t xs j) : j< xs.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,get,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp get).1

theorem Team.lanes (T : Team σ group xs') (ht : group t) :
    (σ.Finished t ∧ Prefix σ.H t (xs' t) (xs' t).length) ∨ ∃ j, Pending σ t (xs' t) j := by
  obtain ⟨_,run⟩ := T.paths ht
  rcases T.rnd.peers t (T.launch ht) with fin|⟨b,wait⟩
  · exact .inl ⟨fin,Soft.finished_prefix run fin⟩
  obtain ⟨z,P,i,j,a,r,k,l,o,pt,hx,after_,pre,hs,hr,ev,hit,blocking⟩ :=
    Soft.pending_record run T.rnd (T.launch ht) wait
  exact .inr ⟨j,after_,pre,_,z,P,i,b,wait,pt,a,hx,r,hs,hr,k,l,o,ev,hit,blocking⟩

theorem Reached.prefix (R : Reached σ group xs' lo) (T : Team σ group xs') (ht : group t) :
    ∃ j, lo t ≤ j ∧ Prefix σ.H t (xs' t) j := by
  rcases T.lanes ht with ⟨_,fin⟩|⟨j,h⟩
  · exact ⟨_,R.bound ht,fin⟩
  exact ⟨j,R.runs ht h,h.2.1⟩

theorem Reached.same (R : Reached σ group xs' lo)
    (eq : ∀ ⦃t⦄, group t → lo t=hi t) : Reached σ group xs' hi := by
  refine ⟨fun _ h => (eq h).symm.trans_le (R.bound h),?_,fun _ _ h p =>
    (eq h).symm.trans_le (R.runs h p)⟩
  intro t u ht hu hx hw
  rw [←eq ht,←eq hu,R.aligned ht hu hx hw]

theorem Team.finished (T : Team σ group xs') (ht : group t)
    (R : Reached σ group xs' fun s => (xs' s).length) : σ.Finished t := by
  rcases T.lanes ht with ⟨fin,_⟩|⟨_,h⟩
  · exact fin
  exact (h.lt.not_ge (R.runs ht h)).elim

theorem Team.start (T : Team σ group xs')
    (front : ∀ ⦃t⦄, group t → startup c f t (t.2.2.val/32) <+: xs' t) :
    Reached σ group xs' fun t => (startup c f t (t.2.2.val/32)).length := by
  refine ⟨fun _ ht => (front ht).length_le,?_,fun _ _ _ pend => pend.1⟩
  intro t u ht hu hx hw
  have count {v} (hv : group v) :
      meetings ((xs' v).take (startup c f v (v.2.2.val/32)).length) =
        setupCount (v.2.2.val/32) := by
    obtain ⟨tail,eq⟩ := front hv
    rw [←eq,List.take_left]
    simpa using (Tile.setup_script σ.H (T.launch hv) (v.2.2.val/32)).total
  rw [count ht,count hu,hw]

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
