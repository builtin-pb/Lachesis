import Kernels.DeepSeekRouter.Producer.Cuts

/-! # Selecting four groups

The first eight lanes of warp zero read the eight sums. Other lanes
start at negative infinity. No assumption about a sum is used to justify
a guarded member lookup. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j s : Nat} {rs : Acts}

theorem Pair.value_eq (r : Pair) : r.value = Key.index r.lower :=
  Key.index_winner r.tables

theorem Pair.value_lt (r : Pair) : r.value < 65536 := by
  rw [r.value_eq,Key.index,a_low (w:=32) (y:=65535) (k:=16) rfl (by decide)]
  exact Nat.mod_lt _ (Nat.two_pow_pos 16)

theorem Pair.xor_value (r : Pair) :
    AluOp.apply (.xor 32) [AluOp.apply (.and 32) [r.lower,65535],65535] = r.value := by
  rw [r.value_eq,Key.index,a_low (w:=32) (y:=65535) (k:=16) rfl (by decide),
    a_low (w:=32) (y:=65535) (k:=16) rfl (by decide),Key.xor_index (by omega),a_not]
  omega

private theorem loadGroup (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 180 7 (routeRegs t) rs) :
    ∃ y s, (if lane t < 8 then Loaded 4 y s else s = 4286578688) ∧
      W T g i (groupsAt t j) 188 7 ((149,s)::(147,8)::routeRegs t)
        (rs ++ ([(j,param (S:=S) g t 188 4 8)] ++ groupRead (S:=S) t j y)) := by
  have p := p.get H ht 188 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.groups.1
  producer_alu p 1
  have p := p.pin (w := if lane t < 8 then 0 else 1) (by
    rw [a_ges,toInt_small (by decide),toInt_small (by unfold lane; omega)]
    unfold ind; split_ifs <;> omega)
  producer_alu p 1
  by_cases h : lane t < 8
  · rw [ite_eq_left h] at p
    have p := p.branch rfl site_ok rfl
    producer_alu p 3
    obtain ⟨y,s,hv,_,p⟩ := p.load rfl site_ok
      (congrArg some (shared_address (base:=512) (p:=lane t) (by omega)))
      (shared_bytes H ht (p:=512+lane t) (by omega))
    refine ⟨y,s,by rw [ite_eq_left h]; exact hv,?_⟩
    rw [groupRead,ite_eq_left h,groupsAt,ite_eq_left h,← List.append_assoc]
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    have p := p.branch rfl site_ok rfl
    refine ⟨.leftover,4286578688,by rw [ite_eq_right h],?_⟩
    rw [groupRead,ite_eq_right h,groupsAt,ite_eq_right h,List.append_nil]
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem replace_lt {z l : Nat} (r : Pair) (hz : z < 2^64) :
    replace r (Key.reset l) z < 2^64 := by
  unfold replace
  rw [AluOp.apply]
  split
  · exact hz
  · exact Key.reset_lt _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem selectGroups (p : W T g i j 188 7 ((149,s)::(147,8)::routeRegs t) rs) :
    ∃ a b c d : Pair, W T g i (j+54) 242 15 (selectedRegs t a b c d)
      (rs ++ groupPairs (S:=S) g t j s a b c d) := by
  let pad := Key.reset (groupTag t)
  let k := groupKey t s
  have hl : groupTag t < 2^32 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have parts := Key.parts_pack (Key.score_lt s) hl
  producer_alu p 9
  obtain ⟨a,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok
    (by decide) rfl rfl parts
  producer_alu p 6
  have p := p.pin (w:=a.value) a.value_eq.symm
  producer_alu p 1
  have p := p.pin (eq_signed (.inr rfl))
  producer_alu p 1
  let k₁ := replace a pad k
  have p := p.pin (w:=k₁) rfl
  have h₁ : k₁ < 2^64 := replace_lt a parts.1
  have p := p.unpack rfl site_ok rfl
  producer_alu p 1
  obtain ⟨b,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok
    (by decide) rfl rfl (Key.parts_split h₁)
  producer_alu p 6
  have p := p.pin (eq_signed (.inr rfl))
  producer_alu p 1
  let k₂ := replace b pad k₁
  have p := p.pin (w:=k₂) rfl
  have h₂ : k₂ < 2^64 := replace_lt b h₁
  have p := p.unpack rfl site_ok rfl
  producer_alu p 1
  obtain ⟨c,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok
    (by decide) rfl rfl (Key.parts_split h₂)
  producer_alu p 6
  have p := p.pin (eq_signed (.inr rfl))
  producer_alu p 1
  let k₃ := replace c pad k₂
  have p := p.pin (w:=k₃) rfl
  have h₃ : k₃ < 2^64 := replace_lt c h₂
  have p := p.unpack rfl site_ok rfl
  producer_alu p 1
  obtain ⟨d,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok
    (by decide) rfl rfl (Key.parts_split h₃)
  producer_alu p 1
  simp only [List.append_assoc] at p
  refine ⟨a,b,c,d,?_⟩
  simp only [groupPairs,List.append_assoc]
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem groups (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 180 7 (routeRegs t) rs) :
    ∃ d : Groups t, W T g i (groupsAt t j + 54) 242 15
      (selectedRegs t d.a d.b d.c d.d) (rs ++ d.events g j) := by
  obtain ⟨v,x,hx,p⟩ := loadGroup H ht p
  obtain ⟨r,u,w,y,p⟩ := selectGroups p
  refine ⟨⟨v,x,hx,r,u,w,y⟩,?_⟩
  rw [Groups.events,← List.append_assoc]
  exact p

end Lachesis.Router.Producer
