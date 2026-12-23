import Proofs.Snapshot.Fp4Gemm.ValidAlloc
import Proofs.Snapshot.Fp4Gemm.Ring

/-! # The allocators' words and the pairs' hand-over bytes

Every access of an allocator's word is a step of that one object, so all are atomic with each other and none reads data. A
pair's hand-over byte is only written and awaited by its two leaders, by relaxed operations of the cluster's scope on that one
byte: these too are atomic, and what is written there is a number. -/
namespace Lachesis.Fp4.Cells
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {u : Nat} {e : E}

/-- A location that every access reaches alone, and atomically with every other, is settled where no write leaves leftovers. -/
theorem settled_of {l : Loc} (atomic : ∀ {x y}, G.In x l → G.In y l → G.IsMemOp x → G.IsMemOp y → ¬G.IsInit x → ¬G.IsInit y → G.AtomicWith x y)
    (full : ∀ {w r}, G.rf w l r → G.obj r = false → G.wv w ≠ .leftover) : Settled G l :=
  ⟨fun ⟨_,_,wr,mem,ix,iy,inX,inY,_,atom,_⟩ => atom (atomic inX inY (.inr wr) mem ix iy),full⟩

/-- **An allocator's word is settled.** -/
theorem settled_alloc (W : Whole T) : Settled G (.alloc u) := by
  have step {e} (at_ : G.In e (.alloc u)) (mem : G.IsMemOp e) (init : ¬G.IsInit e) : G.obj e = true ∧ G.fp e = [.alloc u] := by
    obtain ⟨_,act⟩ := Exec.access_of mem init
    obtain ⟨_,_,_,_,_,_,⟨_,_⟩,_,_,ev,fp,what⟩ := Valid.does_at T W.total (l := .alloc u) trivial act at_
    cases fp
    refine ⟨?_,by rw [Exec.fp,ev]; rfl⟩
    rcases what with ⟨_,_,⟨_,_,_,_,_,op⟩ | ⟨_,_,_,_,op⟩ | ⟨_,_,_,_,op⟩⟩ | ⟨_,op | op⟩ <;> cases op <;> (rw [Exec.obj,Exec.acc?,ev]; rfl)
  refine settled_of (fun x y mx my ix iy => .inr ⟨(step x mx ix).1,(step y my iy).1,fun l => by rw [Exec.In,Exec.In,(step x mx ix).2,(step y my iy).2]⟩) fun {w r} rf data => ?_
  obtain ⟨_,rd,_,at_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  rw [(step at_ (.inl rd) (Exec.Reads.not_init rd)).1] at data; cases data

/-- An access of a pair's hand-over byte is one of its two leaders', strong in the cluster. -/
theorem hand_event (W : Whole T) (at_ : G.In e (.hand u)) (mem : G.IsMemOp e) (init : ¬G.IsInit e) : ∃ (t : Thread ℓ) (m k : Nat) (op : Op Empty .thread),
    u = 2 * pair t ∧ G.ev e = .own t (t,m) k (.acc ⟨[.hand u],op⟩) ∧ G.scope? e = some .cluster := by
  obtain ⟨_,act⟩ := Exec.access_of mem init
  obtain ⟨t,_,m,k,_,_,⟨_,_⟩,_,_,ev,fp,home,what⟩ := Valid.does_at T W.total (l := .hand u) trivial act at_
  cases fp
  refine ⟨t,m,k,_,home,ev,?_⟩
  rcases what with ⟨_,_,_,_,op⟩ | ⟨_,_,_,_,op⟩ <;> cases op <;> (rw [Exec.scope?,Exec.acc?,ev]; rfl)

/-- **A pair's hand-over byte is settled.** -/
theorem settled_hand (W : Whole T) : Settled G (.hand u) := by
  refine settled_of (fun {x y} ax ay mx my ix iy => .inl ?_) fun {w r} rf _ => ?_
  · obtain ⟨t,m,k,o,ht,ex,sx⟩ := hand_event W ax mx ix
    obtain ⟨t',m',k',o',ht',ey,sy⟩ := hand_event W ay my iy
    have group := own_clu v T.host ex ey (by omega)
    exact Exec.MorallyStrong.of_acc ex ey (.inr ⟨by simp only [Exec.ScopeIncludes,sx]; exact group,by simp only [Exec.ScopeIncludes,sy]; exact group.symm⟩)
  · obtain ⟨wr,_,at_,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
    by_cases init : G.IsInit w
    · rw [(Valid.init_value v init at_).2]; exact fun e => by cases e
    · obtain ⟨_,_,_,_,_,_,ev⟩ := Valid.handed_by W.total T wr init at_
      rw [Exec.wv,Exec.acc?,ev]; exact fun e => by cases e

/-- **The grant is carried to all that either leader of the pair does after its allocation.** -/
theorem granted (W : Whole T) {t s : Thread ℓ} {m n k : Nat} {p : Spot} {r r' : StepOut Loc} {g : E} {fp : List Loc} {y : Val} {z : Ev Loc}
    (did : Did T t ⟨0,0,0,0,643⟩ m r) (zero : t.2.val = 0) (even : rank t = 0) (hg : G.ev g = .own t (t,m) 4 (.acc ⟨fp,.rmw .weak (.alloc 0 16) none y⟩))
    (a : Did T s p n r') (zero' : s.2.val = 0) (same : pair s = pair t) (late : (⟨0,0,0,0,643⟩ : Spot) < p) (he : G.ev e = .own s (s,n) k z) :
    G.AloneBefore g e := by
  obtain ⟨t',n',q,d,zs,rs,ps,carry⟩ := Valid.granter W.total a zero' late
  obtain rfl := Valid.same_thread (ps.trans same) (rs.trans even.symm) zs zero
  obtain ⟨rfl,_⟩ := d.same did
  exact carry hg (by decide) he

end Lachesis.Fp4.Cells
