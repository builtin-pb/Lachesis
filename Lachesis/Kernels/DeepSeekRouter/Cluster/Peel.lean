import Kernels.DeepSeekRouter.Cluster.Vector

/-! # The leading scalar stores up to a 16-byte boundary

The host guarantees a four-byte aligned base. The test at 1277 uses
the actual address, so the number of scalar stores depends on the
allocation as well as the expert count. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat} {b : Regs}

def peelRegs (b : Regs) (p hi : Nat) := [(977,p),(973,hi)] ++ b

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem peel {i : Nat} (H : History g S A B) (ht : t.1.val = 1)
    (start count j hi : Nat)
    (low : Segment.Below 969 b) (base : b.lookup 18 = some (Arr.tokenAt.addr A.ℓ))
    (bound : hi ≤ capacity A.ℓ * tile A.ℓ) {p : Nat} (ok : p < hi)
    (q : Segment T i i 1273 11 3 (peelRegs b p hi) []) :
    ∃ k zs, Pads j p hi zs ∧ k ≤ i+50+20*(hi-p) ∧ Segment T i k 1551 11 3 b (emit t A.ℓ start count zs) := by
  have h := text H ht
  have top := bound.trans (padLimit H.contract)
  have lt := cursor_lt H t (p := p) (by omega)
  let addr := cursor A.ℓ p
  have q := q.alu (ns := [p]) (w := p) h rfl rfl rfl rfl rfl (cvt_s (by omega))
  have q := q.alu (ns := [p,4]) (w := 4*p) h rfl rfl rfl rfl rfl (timesFour (by omega))
  have q := q.alu (ns := [Arr.tokenAt.addr A.ℓ,4*p]) (w := addr) h rfl rfl
    (by simp [vals,opd,peelRegs,List.lookup_cons,base]) rfl rfl (Nat.mod_eq_of_lt lt)
  have q := q.alu (ns := [addr,15]) (w := addr%16) h rfl rfl rfl rfl rfl
    (a_low (k := 4) (y := 15) (w := 64) rfl (by decide))
  have q := q.alu (ns := [addr%16,0]) (w := ind (addr%16 = 0))
    h rfl rfl rfl rfl rfl (padEq64 (by omega))
  have q := q.alu (ns := [p]) (w := p) h rfl rfl rfl rfl rfl rfl
  by_cases yes : addr%16 = 0
  · have q := q.branch h rfl rfl (congrArg some (ind_one yes))
    have z := q.frame [(974,p),(973,hi)] 8 low rfl rfl ⟨rfl,rfl,trivial⟩
    obtain ⟨k,zs,pads,time,w⟩ := aligned H ht start count j hi low base bound ok.le (fun _ => yes) z.resume
    exact ⟨k,zs,pads,by omega,z.join w⟩
  have q := q.next h rfl rfl (congrArg some (ind_zero yes))
  have q := q.alu (ns := [Arr.tokenAt.addr A.ℓ]) (w := Arr.tokenAt.addr A.ℓ) h rfl rfl
    (by simp [vals,opd,peelRegs,List.lookup_cons,base]) rfl rfl rfl
  have q := q.alu (ns := [p,2]) (w := 4*p) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 4) rfl]; omega)
  have q := q.alu (ns := [Arr.tokenAt.addr A.ℓ,4*p]) (w := addr) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt lt)
  have q := q.alu (ns := [0xffffffff]) (w := 0xffffffff) h rfl rfl rfl rfl rfl rfl
  have q := q.padOne H ht p 0 rfl rfl rfl rfl (by omega)
  have q := q.alu (ns := [p,1]) (w := p+1) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have q := q.alu (ns := [p+1,hi]) (w := ind (p+1 ≠ hi)) h rfl rfl rfl rfl rfl
    (padNe (by omega) (by omega))
  have q := q.alu (ns := [hi]) (w := hi) h rfl rfl rfl rfl rfl rfl
  by_cases last : p+1 = hi
  · have q := q.next h rfl rfl (congrArg some (ind_zero (not_not.mpr last)))
    have q := q.jump h rfl rfl rfl
    have z := q.frame [(974,hi),(973,hi)] 15 low rfl rfl ⟨rfl,rfl,trivial⟩
    obtain ⟨k,zs,pads,time,w⟩ := aligned H ht start count j hi low base bound le_rfl (by omega) z.resume
    refine ⟨k,(i+11,.padding j p 1)::zs,.cons _ (.inl rfl) ?_,by omega,?_⟩
    · rw [last]; exact pads
    · rw [emit_cons]; exact z.join w
  · have q := q.branch h rfl rfl (congrArg some (ind_one last))
    have z := q.frame [(977,p+1),(973,hi)] 15 low rfl rfl ⟨rfl,rfl,trivial⟩
    obtain ⟨k,zs,pads,time,w⟩ := peel H ht start count j hi low base bound (p := p+1) (by omega) z.resume
    refine ⟨k,(i+11,.padding j p 1)::zs,.cons _ (.inl rfl) pads,by omega,?_⟩
    rw [emit_cons]
    exact z.join w
termination_by hi-p
decreasing_by omega

end Lachesis.Router.Cluster
