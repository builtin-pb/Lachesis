import Kernels.DeepSeekRouter.Cluster.Rules

/-! # The two scalar/vector cases at a cluster rank

The continuation follows the host's parameter fields even when this thread's
issued prefix stops earlier. The two flags share the first vector read. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {allow : Record → Prop}

/-- Conditions on a continuation, independent of the packed records. -/
structure AcceptArgs (t : S.Thread) (allow : Record → Prop) : Prop where
  scalar : ∀ o n, allow (argumentRead (S := S) t.1 param o n (.num (field S.launches[t.1].ℓ o n)))
  vector : ∀ o n, 0 < n → allow (pairRead (S := S) t.1 param o n
    (.num (field S.launches[t.1].ℓ o n)) (.num (field S.launches[t.1].ℓ (o+n) n)))
  pairs : ∀ r, allow r → PairSupplied (S := S) t.1 r

noncomputable def scalar (t : S.Thread) (o n : Nat) : Record :=
  argumentRead (S := S) t.1 param o n (.num (field S.launches[t.1].ℓ o n))

noncomputable def vector (t : S.Thread) (o n : Nat) : Record :=
  pairRead (S := S) t.1 param o n
    (.num (field S.launches[t.1].ℓ o n)) (.num (field S.launches[t.1].ℓ (o+n) n))

namespace Segment
variable {i j pc m c : Nat} {b : Regs} {rs : Events} {a : Src Reg} {x y n o v w : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}

private theorem load_clu {e : Env Reg Location} {s z : State} {r : Record} {ds : List Reg}
    (line : e.code[s.pc]? = some (none,.ld .weak (.sp .param) n ds a))
    (hn : Next e s r z) : z.clu = s.clu := by
  have hs {s z : State} {r : Record}
      (line : e.code[s.pc]? = some (none,.ld .weak (.sp .param) n ds a))
      (h : Valid e s r z) : z.clu = s.clu := by
    obtain ⟨_,cs,_,_,_,_,hz⟩ := valid_ldv line h
    rw [hz]
    have folded (l : List (Reg × Val × Nat)) (q : State) :
        (l.foldl (fun t p => t.set p.1 p.2.2) q).clu = q.clu := by
      induction l generalizing q with
      | nil => rfl
      | cons p l ih => rw [List.foldl_cons,ih]; rfl
    exact folded (ds.zip cs) s
  rcases hn with h|h
  · exact hs line h
  cases h with
  | error => rfl
  | @unset _ _ _ b full _ _ _ _ h _ => exact hs (s := {s with regs := full}) (z := b) line h

variable (p : Segment T i j pc m c b rs)
    (H : History g S A B) (ht : t.1.val = 1) (ad : AcceptArgs (S := S) t allow)
    (hp : Nat.blt pc 2254 = true)

include p H ht ad hp

theorem fieldAt
    (hc : cluster.line pc = (none,.ld .weak (.sp .param) n [x] a))
    (ha : opd (window t) b a = some (param.base + o)) (hn : 0 < n)
    (hal : param.align % n = 0) (ho : o % n = 0) (he : o+n ≤ param.size)
    (hv : field B.ℓ o n = v) :
    Segment T i (j+1) (pc+1) m c ((x,v)::b) (rs ++ [(j,scalar t o n)]) := by
  have h := text H ht
  have val : field S.launches[t.1].ℓ o n = v := by rw [second H ht]; exact hv
  rw [← val]
  refine ⟨p.toWalk.loadFieldAt (o := o) H h hp hc ha hn (argument H ht) hal ho he rfl (ad.scalar _ _),
    (load_clu (p.here.fetch h hp hc) (T.next _ (p.toWalk.active h hp))).trans p.phase⟩

theorem pairAt
    (hc : cluster.line pc = (none,.ld .weak (.sp .param) n [x,y] a))
    (ha : opd (window t) b a = some (param.base + o)) (hn : 0 < n)
    (hal : param.align % (n*2) = 0) (ho : o % (n*2) = 0) (he : o+n*2 ≤ param.size)
    (hv : field B.ℓ o n = v) (hw : field B.ℓ (o+n) n = w) :
    Segment T i (j+1) (pc+1) m c ((y,w)::(x,v)::b) (rs ++ [(j,vector t o n)]) := by
  have h := text H ht
  have val : field S.launches[t.1].ℓ o n = v := by rw [second H ht]; exact hv
  have val' : field S.launches[t.1].ℓ (o+n) n = w := by rw [second H ht]; exact hw
  rw [← val,← val']
  refine ⟨p.toWalk.loadPairAt (o := o) H h hp hc ha hn (argument H ht) hal ho he rfl rfl
      (ad.vector _ _ hn) ad.pairs,
    (load_clu (p.here.fetch h hp hc) (T.next _ (p.toWalk.active h hp))).trans p.phase⟩

end Segment
end Lachesis.Router.Cluster
