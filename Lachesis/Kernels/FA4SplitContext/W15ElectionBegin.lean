import Kernels.FA4SplitContext.W15ElectionEnter

/-! # Select the PC 370 successor in the last warp -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m i k j : Nat} {o : Offer} {ins : Offers}

namespace Enter
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16384 in
private theorem dispatch (ht : t.1.val=1) (high : 6 ≤ m) :
    Enter H t m i o 158 3 ((37,1024)::core c t.2.1.val) := by
  refine alu (v:=3392) rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine pass rfl rfl (by change 3 < m; omega) rfl rfl nofun ?_
  refine pass rfl rfl (by change 3 < m; omega) rfl rfl (fun _ => arrive (H:=H) ht) ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=3400) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine pass rfl rfl (by change 4 < m; omega) rfl rfl nofun ?_
  refine pass rfl rfl (by change 4 < m; omega) rfl rfl (fun _ => arrive (H:=H) ht) ?_
  refine alu (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=0) rfl rfl rfl ?_
  refine pass rfl rfl (by change 5 < m; omega) rfl rfl (fun _ => adjust (H:=H) ht) ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=0) rfl rfl rfl ?_
  refine alu (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=0) rfl rfl rfl ?_
  intro j s P hs
  refine ⟨_,_,P,hs.pc,hs.mt,fun _ _ hv => hs.kn (Keeps.lookup ?_ hv),trivial⟩
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem begin (ht : t.1.val=1) (high : 6 ≤ m) :
    Enter H t m i o 31 3 ((37,1024)::core c t.2.1.val) := by
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  refine alu (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=1) rfl rfl rfl ?_
  intro j s P hs
  refine dispatch ht high P ⟨hs.pc,hs.mt,fun _ _ hv => hs.kn (Keeps.lookup ?_ hv),trivial⟩
  repeat' first | exact True.intro | refine And.intro rfl ?_
end Enter

theorem starting (all : ∀ u, H.Present u) (ht : t.1.val = 1) (hw : t.2.2.val/32 = 15)
    (high : 6 ≤ m)
    (hit : ownAt H.runs t i k j = some (.meet ((S.prog.env t).meet full m) o ins)) :
    ∃ l s, Journey H t m i o l s ∧ At (fun _ => True) s 370 6 (core c t.2.1.val) := by
  obtain ⟨s,z,hs,le,run⟩ := boot all ht hw high hit
  refine Enter.begin ht high (s:=s) (j:=33)
    ⟨ht,hw,.start hs,le,⟨z,run⟩,k,j,ins,hit⟩
    ⟨hs.pc,hs.mt,fun _ _ hv => hs.kn (Keeps.lookup ?_ hv),trivial⟩
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.starting
