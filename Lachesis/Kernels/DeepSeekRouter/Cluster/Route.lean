import Kernels.DeepSeekRouter.Cluster.Maps
import Kernels.DeepSeekRouter.Cluster.Exit

/-! # The complete slot epilogue -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j m : Nat} {d : Contribution} {u : Word} {rs : Events}

def finalRegs (t : S.Thread) (k : KLaunch) : Regs :=
  [(13,1),(1163,slot t),(43,8*rows k)]

theorem zero64 {x : Nat} (hne : x ≠ 0) (hx : x < 2^64) :
    AluOp.apply (.setp .eq 64 true) [x,0] = 0 := by
  have h : toInt 64 x ≠ toInt 64 0 := by
    unfold toInt
    rw [Nat.mod_eq_of_lt hx]
    split_ifs <;> omega
  simp [AluOp.apply,Cmp.on,Cmp.test,h]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem writeMaps (H : History g S A B) (ht : t.1.val = 1)
    (hs : slot t < 8*rows A.ℓ)
    (p : Segment T i j 1932 m 4 (mapsRegs t A.ℓ d u) rs) :
    ∃ r, (d.high.bits < 256 → TokenStore t A.ℓ (placed d u) r) ∧
      Segment T i (afterMaps d j) 1953 m 4 (finalRegs t A.ℓ) (rs ++ maps t A.ℓ d j u r) := by
  have h := text H ht
  have hu := (slot_bound H ht).1
  have p := p.alu (ns := [0,0]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [slot t,4]) (w := 4*slot t) h rfl rfl rfl rfl rfl
    (timesFour (by omega))
  let addr := Arr.placeOf.addr A.ℓ + 4*slot t
  have p := p.alu (ns := [Arr.placeOf.addr A.ℓ,4*slot t]) (w := addr) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (word_addr t H .placeOf (idx := slot t) rfl hs))
  have p := p.array H ht .placeOf (slot t) (placeWord d u) rfl rfl (.inr rfl) rfl hs rfl rfl
  let bad := ind (256 ≤ d.high.bits)
  have p := p.alu (ns := [1,bad]) (w := 1) h rfl rfl rfl rfl rfl
    (by unfold bad ind; split <;> rfl)
  have p := p.branch h rfl rfl rfl
  have p := p.alu (ns := [Arr.tokenAt.addr A.ℓ,0]) (w := 0) h rfl rfl rfl rfl rfl
    (zero64 (H.contract.arrays .tokenAt).1 (address_lt _ _))
  have p := p.alu (ns := [0,bad]) (w := bad) h rfl rfl rfl rfl rfl
    (by unfold bad ind; split <;> rfl)
  by_cases hy : d.high.bits < 256
  · have p := p.next h rfl rfl (congrArg some (ind_zero (show ¬256 ≤ d.high.bits by omega)))
    obtain ⟨r,gr,p⟩ := tokenAt (idx := placeWord d u) H ht p rfl rfl rfl rfl rfl ⟨rfl,rfl,rfl⟩
    rw [placeWord,ite_eq_left hy] at gr
    refine ⟨r,fun _ => gr,?_⟩
    rw [afterMaps,maps,ite_eq_left hy,ite_eq_left hy,← List.append_assoc]
    exact p
  · have p := p.branch h rfl rfl (congrArg some (ind_one (show 256 ≤ d.high.bits by omega)))
    refine ⟨⟨[],[]⟩,fun no => (hy no).elim,?_⟩
    rw [afterMaps,maps,ite_eq_right hy,ite_eq_right hy,List.append_nil]
    exact p.keep _ ⟨rfl,rfl,rfl,trivial⟩

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem route (H : History g S A B) (ht : t.1.val = 1)
    (p : Segment T i i 1912 m 4 (routeRegs t A.ℓ d) []) :
    ∃ (u : Word) (r : Record),
      (slot t < 8*rows A.ℓ → d.high.bits < 256 →
        u.preferred (Follows (S := S) t.1 allow) (Region.offsets.word (rank t) d.high.bits) ∧
        TokenStore t A.ℓ (placed d u) r) ∧
      Segment T i (atExit t A.ℓ d i) 2236 m 4 [(13,1)] (routed t A.ℓ d i u r) := by
  have h := text H ht
  have hu := (slot_bound H ht).1
  have hn := H.contract.tokens
  by_cases hs : slot t < 8*rows A.ℓ
  · obtain ⟨u,gu,p⟩ := identify H ht hs p
    obtain ⟨r,gr,p⟩ := writeMaps H ht hs p
    have p := p.alu (ns := [slot t,2048]) (w := slot t+2048) h rfl rfl rfl rfl rfl
      (Nat.mod_eq_of_lt (by omega))
    have p := p.alu (ns := [slot t+2048,8*rows A.ℓ]) (w := 1) h rfl rfl rfl rfl rfl
      (by rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_one (by omega)])
    have p := p.branch h rfl rfl rfl
    refine ⟨u,r,fun _ hx => ⟨gu hx,gr hx⟩,?_⟩
    rw [atExit,routed,ite_eq_left hs,ite_eq_left hs]
    exact p.keep _ ⟨rfl,trivial⟩
  · have p := p.alu (ns := [slot t,8*rows A.ℓ]) (w := 1) h rfl rfl rfl rfl rfl
      ((slot_test H ht).trans (ind_one (by omega)))
    have p := p.branch h rfl rfl rfl
    refine ⟨⟨.leftover,0⟩,⟨[],[]⟩,fun no => (hs no).elim,?_⟩
    rw [atExit,routed,ite_eq_right hs,ite_eq_right hs]
    exact p.keep _ ⟨rfl,trivial⟩

end Lachesis.Router.Cluster
