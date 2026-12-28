import Kernels.DeepSeekRouter.Cluster.Peer

/-! # Reading one row of the distributed histogram -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat}

def peersRegs (k : KLaunch) (t : S.Thread) (d : Contribution) (u : Nat → Word) : Nat → Regs
  | 0 => (574,0)::(573,0)::d.retained t k
  | r+1 => (histReg r,obtained k r (u r))::peersRegs k t d u r

variable (d : Contribution)

private theorem peer_invariant (k : KLaunch) (t : S.Thread) (u : Nat → Word) (r : Nat) :
    let b := peersRegs k t d u r
    Segment.Below (575+22*r-min r 1) b ∧ b.lookup 0 = some (tid t) ∧ b.lookup 2 = some 8 ∧ b.lookup 6 = some (tid t) ∧
      b.lookup 24 = some (rows k) := by
  induction r with
  | zero =>
    refine ⟨?_,rfl,rfl,rfl,rfl⟩
    have all : (peersRegs k t d u 0).all (fun x => decide (x.1 < 575)) = true := by
      rw [peersRegs,Contribution.retained]
      split <;> rfl
    exact fun a ha => of_decide_eq_true (List.all_eq_true.mp all a ha)
  | succ r ih =>
    obtain ⟨lo,z,a,b,c⟩ := ih
    rw [peersRegs]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [histReg]; omega
      · have := lo _ hx; omega
    · rwa [AllReduce.Poll.lookup_ne (by unfold histReg; omega)]
    · rwa [AllReduce.Poll.lookup_ne (by unfold histReg; omega)]
    · rwa [AllReduce.Poll.lookup_ne (by unfold histReg; omega)]
    · rwa [AllReduce.Poll.lookup_ne (by unfold histReg; omega)]

private theorem prior (k : KLaunch) (t : S.Thread) (i n : Nat)
    (u v : Nat → Word) (eq : ∀ r < n, u r = v r) :
    peersRegs k t d u n = peersRegs k t d v n ∧
    peersEvents k t i u n = peersEvents k t i v n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun r hr => eq _ (by omega))
    simp only [peersRegs,peersEvents,a,b,eq n (by omega),and_self]

theorem fetch (H : History g S A B) (ht : t.1.val = 1)
    (p : Segment T i i 787 4 2 ((574,0)::(573,0)::d.retained t A.ℓ) [])
    (n : Nat) (hn : n ≤ 8) :
    ∃ u : Nat → Word, (∀ r < n, Peer A.ℓ t r (Follows (S := S) t.1 allow) (u r)) ∧
      Segment T i (peerAt A.ℓ i n) (localAt n) 4 2
        (peersRegs A.ℓ t d u n) (peersEvents A.ℓ t i u n) := by
  induction n with
  | zero => exact ⟨fun _ => ⟨.num 0,0⟩,fun _ h => (Nat.not_lt_zero _ h).elim,p⟩
  | succ n ih =>
    obtain ⟨u,sound,q⟩ := ih (by omega)
    obtain ⟨lo,b0,b2,b6,b24⟩ := peer_invariant d A.ℓ t u n
    obtain ⟨w,hw,z⟩ := peer H ht (r := n) hn q.resume lo b0 b2 b6 b24
    let v := Function.update u n w
    have same : ∀ r < n, v r = u r := fun r hr => Function.update_of_ne hr.ne w u
    have nv : v n = w := Function.update_self _ _ _
    refine ⟨v,?_,?_⟩
    · intro r hr
      obtain h|rfl := (Nat.le_of_lt_succ hr).lt_or_eq
      · rw [same r h]; exact sound _ h
      · rw [nv]; exact hw
    · obtain ⟨a,b⟩ := prior d A.ℓ t i n v u same
      rw [peerAt,peersRegs,peersEvents,nv,a,b]
      exact q.join z

end Lachesis.Router.Cluster
