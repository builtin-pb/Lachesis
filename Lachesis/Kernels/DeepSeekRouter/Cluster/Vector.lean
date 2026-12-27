import Kernels.DeepSeekRouter.Cluster.Tail

/-! # Groups of four consecutive padding words -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat} {b : Regs}

theorem emit_cons (t : S.Thread) (k : KLaunch) (start count j p n i : Nat) (zs : Stores) :
    emit t k start count ((i,.padding j p n)::zs) =
      [(i,pad t k p n)] ++ emit t k start count zs := rfl

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
private theorem padVector {i : Nat} (H : History g S A B) (ht : t.1.val = 1)
    (start count j hi : Nat)
    (low : Segment.Below 952 b) (base : b.lookup 18 = some (Arr.tokenAt.addr A.ℓ))
    (bound : hi ≤ capacity A.ℓ * tile A.ℓ) {p : Nat}
    (ok : p+4 ≤ hi) (align : cursor A.ℓ p % 16 = 0)
    (q : Segment T i i 2217 11 3 (padRegs b p hi) []) :
    ∃ k zs, Pads j p hi zs ∧ k ≤ i+32+4*(hi-p) ∧ Segment T i k 1529 11 3 b (emit t A.ℓ start count zs) := by
  have h := text H ht
  have top := bound.trans (padLimit H.contract)
  have q := q.alu (ns := [Arr.tokenAt.addr A.ℓ]) (w := Arr.tokenAt.addr A.ℓ) h rfl rfl
    (by simp [vals,opd,padRegs,List.lookup_cons,base]) rfl rfl rfl
  have q := q.alu (ns := [p,4]) (w := 4*p) h rfl rfl rfl rfl rfl (timesFour (by omega))
  have q := q.alu (ns := [Arr.tokenAt.addr A.ℓ,4*p]) (w := cursor A.ℓ p) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (cursor_lt H t (p := p) (by omega)))
  have q := q.alu (ns := [0xffffffff]) (w := 0xffffffff) h rfl rfl rfl rfl rfl rfl
  have q := q.padFour H ht p rfl rfl rfl rfl (by omega) align
  have q := q.alu (ns := [p,4]) (w := p+4) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have q := q.alu (ns := [hi,p+4]) (w := hi-(p+4)) h rfl rfl rfl rfl rfl
    (a_sub_nat ok (by omega))
  have q := q.alu (ns := [hi-(p+4),3]) (w := ind (3 < hi-(p+4))) h rfl rfl rfl rfl rfl
    (padGt (by omega) (by decide))
  have go : ∃ k zs, Pads j (p+4) hi zs ∧ k ≤ i+32+4*(hi-p) ∧
      Segment T (i+9) k 1529 11 3 b (emit t A.ℓ start count zs) ∧
      Segment T i (i+9) (if 3 < hi-(p+4) then 2217 else 2226) 11 3 (padRegs b (p+4) hi)
        [(i+4,pad t A.ℓ p 4)] := by
    by_cases more : 3 < hi-(p+4)
    · have q := q.branch h rfl rfl (congrArg some (ind_one more))
      have z := q.frame [(957,p+4),(956,hi)] 9 low rfl rfl ⟨rfl,rfl,trivial⟩
      have aligned : cursor A.ℓ (p+4) % 16 = 0 := by unfold cursor at *; omega
      obtain ⟨k,zs,pads,time,w⟩ := padVector H ht start count j hi low base bound (by omega) aligned z.resume
      exact ⟨k,zs,pads,by omega,w,by rw [ite_eq_left more]; exact z⟩
    · have q := q.next h rfl rfl (congrArg some (ind_zero more))
      have z := q.frame [(957,p+4),(956,hi)] 9 low rfl rfl ⟨rfl,rfl,trivial⟩
      have jump := z.resume.jump h rfl rfl rfl
      obtain ⟨k,zs,pads,time,w⟩ := tail H ht start count j (p+4) hi low base bound ok (by omega) jump.resume
      exact ⟨k,zs,pads,by omega,jump.join w,by rw [ite_eq_right more]; exact z⟩
  obtain ⟨k,zs,pads,time,w,z⟩ := go
  refine ⟨k,(i+4,.padding j p 4)::zs,.cons _ (.inr rfl) pads,time,?_⟩
  rw [emit_cons]
  exact z.join w
termination_by hi-p
decreasing_by omega

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem aligned (H : History g S A B) (ht : t.1.val = 1)
    (start count j hi : Nat)
    (low : Segment.Below 952 b) (base : b.lookup 18 = some (Arr.tokenAt.addr A.ℓ))
    (bound : hi ≤ capacity A.ℓ * tile A.ℓ) {p : Nat}
    (ok : p ≤ hi) (align : p < hi → cursor A.ℓ p % 16 = 0)
    (q : Segment T i i 1445 11 3 (padRegs b p hi) []) :
    ∃ k zs, Pads j p hi zs ∧ k ≤ i+36+4*(hi-p) ∧ Segment T i k 1529 11 3 b (emit t A.ℓ start count zs) := by
  have h := text H ht
  have top := bound.trans (padLimit H.contract)
  have q := q.alu (ns := [hi,p]) (w := hi-p) h rfl rfl rfl rfl rfl
    (a_sub_nat ok (by omega))
  have q := q.alu (ns := [hi-p,4]) (w := ind (hi-p < 4)) h rfl rfl rfl rfl rfl
    (padLt (by omega) (by decide))
  by_cases short : hi-p < 4
  · have q := q.branch h rfl rfl (congrArg some (ind_one short))
    have z := q.frame [(957,p),(956,hi)] 4 low rfl rfl ⟨rfl,rfl,trivial⟩
    obtain ⟨k,zs,pads,time,w⟩ := tail H ht start count j p hi low base bound ok short z.resume
    exact ⟨k,zs,pads,by omega,z.join w⟩
  · have q := q.next h rfl rfl (congrArg some (ind_zero short))
    have q := q.jump h rfl rfl rfl
    have z := q.frame [(957,p),(956,hi)] 4 low rfl rfl ⟨rfl,rfl,trivial⟩
    obtain ⟨k,zs,pads,time,w⟩ := padVector H ht start count j hi low base bound (by omega)
      (align (by omega)) z.resume
    exact ⟨k,zs,pads,by omega,z.join w⟩

end Lachesis.Router.Cluster
