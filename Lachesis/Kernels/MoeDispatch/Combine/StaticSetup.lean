import Kernels.MoeDispatch.Combine.StaticLong
import Kernels.MoeDispatch.Combine.Choose

/-! # Address setup without any restriction on the source count -/

namespace Lachesis.Dispatch.Combine.Static
open Front Flow

variable {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {i k c r u n y : Nat} {C : Calls}

set_option maxRecDepth 9000
set_option maxHeartbeats 2500000

private theorem group {n : Nat} :
    ∃ g ≤ 2, ∀ {S : Launches} {t : S.Thread} {good : Record → Prop}
      {T : Track (S.prog.env t) good} {i m y u : Nat},
      OfText (S.prog.env t) combineText.line Site.combineEnd 0 →
      T.Walk i i 180 m (atChoice n y u) [] →
      T.Walk i (i+5) 185 m ((161,g)::atChoice n y u) [] := by
  let b := ind (8 < n%2^32)
  let c := ind (16 < n%2^32)
  have small : b+c ≤ 2 := by unfold b c ind; split_ifs <;> omega
  refine ⟨b+c,small,?_⟩
  intro S t good T i m y u h p
  have p := p.alu (ns:=[n,8]) (w:=b) h rfl rfl rfl rfl rfl (by rw [a_gtu]; rfl)
  have p := p.alu (ns:=[1,0,b]) (w:=b) h rfl rfl rfl rfl rfl (by unfold b ind; split <;> rfl)
  have p := p.alu (ns:=[n,16]) (w:=c) h rfl rfl rfl rfl rfl (by rw [a_gtu]; rfl)
  have p := p.alu (ns:=[1,0,c]) (w:=c) h rfl rfl rfl rfl rfl (by unfold c ind; split <;> rfl)
  have p := p.alu (ns:=[b,c]) (w:=b+c) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

private theorem prepare (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hu : u < 256) (p : Trace (t:=t) T i k 180 (atChoice n y u)) :
    ∃ k d z a, Steps d ∧ a < 896 ∧ Trace (t:=t) T i k 222 (longRegs y d z a) := by
  obtain ⟨g,hg,enter⟩ := group (n:=n)
  let d := 256 / (2^g)
  let a := u / (2^g)
  have hd : Steps d := by unfold d; interval_cases g <;> simp [Steps]
  have ha : a < 896 := (Nat.div_le_self u _).trans_lt (by omega)
  have hb : 16*base d a < 14336 := by
    unfold Steps at hd
    rcases hd with h|h|h <;> unfold base <;> rw [h] <;> omega
  let z := AluOp.apply (.and 32) [2^g-1,u%32]
  have q := enter h p.walk
  have q := q.alu (ns:=[1]) (w:=1) h rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[1,g]) (w:=2^g) h rfl rfl rfl rfl rfl (by interval_cases g <;> rfl)
  have q := q.alu (ns:=[u,31]) (w:=u%32) h rfl rfl rfl rfl rfl (a_low (k:=5) rfl (by decide))
  have q := q.alu (ns:=[2^g,4294967295]) (w:=2^g-1) h rfl rfl rfl rfl rfl (by interval_cases g <;> rfl)
  have q := q.alu (ns:=[2^g-1,u%32]) (w:=z) h rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[u,5]) (w:=u/32) h rfl rfl rfl rfl rfl
    (by rw [a_shr,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]; rfl)
  have q := q.alu (ns:=[5,g]) (w:=5-g) h rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by decide))
  have q := q.alu (ns:=[u/32,5-g]) (w:=base d a) h rfl rfl rfl rfl rfl
    (by
      unfold d a base
      interval_cases g
      · rw [a_shl (P:=32) rfl]; omega
      · rw [a_shl (P:=16) rfl]; omega
      · rw [a_shl (P:=8) rfl]; omega)
  have q := q.alu (ns:=[base d a,4]) (w:=16*base d a) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=16) rfl]; omega)
  have q := q.alu (ns:=[16*base d a,14336]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by decide),toInt_small (by omega)]; exact ind_zero (by omega))
  have q := q.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at q
  have q := q.alu (ns:=[256]) (w:=256) h rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[256,g]) (w:=d) h rfl rfl rfl rfl rfl (by unfold d; interval_cases g <;> rfl)
  have q := q.alu (ns:=[u%32,g]) (w:=a-base d a) h rfl rfl rfl rfl rfl
    (by
      rw [a_shr,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
      unfold d a base
      interval_cases g
      · change u%32/1 = _; omega
      · change u%32/2 = _; omega
      · change u%32/4 = _; omega)
  have q := q.alu (ns:=[a-base d a,4]) (w:=16*(a-base d a)) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=16) rfl]; omega)
  have p := (p.silent q).keep [(11,14336),(82,y),(166,z),(170,16*base d a),
      (173,d),(175,16*(a-base d a))] (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  have skip : check 200 212 [11,82,166,170,173,175] := by decide +kernel
  obtain ⟨k,_,p⟩ := p.region h (by decide : 200 ≤ 212) skip
  have le : base d a ≤ a := Nat.div_mul_le_self _ _
  have bound : d ≤ 256 := by unfold Steps at hd; omega
  have q := p.walk.alu (ns:=[16*(a-base d a),16*base d a]) (w:=16*a) h rfl rfl rfl rfl rfl
    (by rw [a_add]; omega)
  have q := q.alu (ns:=[16*a]) (w:=16*a) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  have q := q.alu (ns:=[d,16]) (w:=16*d) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide)]; omega)
  have q := q.alu (ns:=[d,4]) (w:=16*d) h rfl rfl rfl rfl rfl (by rw [a_shl (P:=16) rfl]; omega)
  have p := (p.silent q).keep (longRegs y d z a) (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  have skip : check 216 222 [11,82,166,170,189,190,191] := by decide +kernel
  obtain ⟨k,_,p⟩ := p.region h (by decide : 216 ≤ 222) skip
  exact ⟨_,_,_,_,hd,ha,p⟩

theorem execute (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = c)
    (hx : t.2.1.val < C.rows c r) (hu : u < 256)
    (p : Trace (t:=t) T i k 103 (atCount (output C c r t.2.1.val) u)) :
    End (t:=t) T i := by
  let y := output C c r t.2.1.val
  have q := p.walk.alu (ns:=[7168,7]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have q := q.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at q
  obtain ⟨v,d,q⟩ := q.read1 h rfl rfl rfl (H.count_vec t hc)
  let n := reply v d 0
  let pred := AluOp.apply (.setp .gt 32 true) [n,2]
  have q := q.alu (ns:=[n,2]) (w:=pred) h rfl rfl rfl rfl rfl rfl
  have q := q.branch (w:=pred) h rfl rfl rfl
  have q := q.keep (atChoice n y u) (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  have p := p.join q (by
    intro a r hr
    simp only [List.nil_append,List.mem_singleton,Prod.mk.injEq] at hr
    obtain ⟨_,rfl⟩ := hr
    simp [Local,readVec,AllReduce.sharedVec,Op.writes])
  by_cases he : pred = 0
  · rw [ite_eq_left he] at p
    have p := (p.silent (Combine.small h hu p.walk)).keep (shortRegs y u)
      (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    exact short H h hc hr hj hx (by omega) p
  rw [ite_eq_right he] at p
  obtain ⟨_,_,_,_,hd,ha,path⟩ := prepare h hu p
  exact long H h hc hr hj hx hd ha path

end Lachesis.Dispatch.Combine.Static
#print axioms Lachesis.Dispatch.Combine.Static.execute
