import Kernels.MoeDispatch.Combine.Store
import Kernels.MoeDispatch.Combine.ShortSum
import Kernels.MoeDispatch.Combine.Announce
import Kernels.MoeDispatch.Meeting

/-! # Store classification before trusting shared counts

Only the stride and address survive the small loop. Neither the loaded
values nor the decision whether to make each input load affects them. -/

namespace Lachesis.Dispatch.Combine.Static
open Front Flow

variable {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {i k c r a pc : Nat} {b : Regs} {C : Calls}

def End (T : Track (S.prog.env t) good) (i : Nat) : Prop :=
  ∃ j, Trace (t:=t) T i j (S.prog.env t).code.length []

theorem jump_exit (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (p : Trace (t:=t) T i k pc b) (lt : Nat.blt pc Site.combineEnd = true)
    (line : combineText.line pc = (none,.bra Site.combineTrigger)) : End (t:=t) T i := by
  have q := p.walk.jump h lt line
  obtain ⟨f,q⟩ := q.launchDependents h rfl rfl
  have q := q.exit h rfl rfl
  refine ⟨_,p.join q ?_⟩
  intro a r hr
  simp [trigger] at hr
  rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [Local]

def shortRegs (y a : Nat) : Regs :=
  [(11,14336),(82,y),(87,16*a),(93,4096)]

set_option maxRecDepth 9000
set_option maxHeartbeats 1300000

private theorem short_step (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = c)
    (hx : t.2.1.val < C.rows c r) (ha : a < 896)
    (p : Trace (t:=t) T i k 117 (shortRegs (output C c r t.2.1.val) a)) :
    ∃ l, Trace (t:=t) T i l (if a+256 < 896 then 117 else 179)
      (shortRegs (output C c r t.2.1.val) (a+256)) := by
  let y := output C c r t.2.1.val
  obtain ⟨hy,mem⟩ := write_address H t hc hr hj hx ha
  have h₁ : check 117 168 [11,82,87,93] := by decide +kernel
  obtain ⟨k,_,p⟩ := p.region h (by decide : 117 ≤ 168) h₁
  have q := p.walk.alu (ns:=[16*a,1]) (w:=8*a) h rfl rfl rfl rfl rfl (Short.halve ha)
  have q := q.alu (ns:=[8*a,2]) (w:=16*a) h rfl rfl rfl rfl rfl
    (by rw [mulWide32 _ (by omega) (by decide)]; omega)
  have q := q.alu (ns:=[y,16*a]) (w:=y+16*a) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt hy)
  have p := (p.silent q).keep ((151,y+16*a)::shortRegs y a)
    (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  have h₂ : check 171 175 [151,11,82,87,93] := by decide +kernel
  obtain ⟨k,_,p⟩ := p.region h (by decide : 171 ≤ 175) h₂
  have p := p.store h rfl rfl
    (show some (ofInt 64 (↑(y+16*a)+0)) = some (y+16*a) from
      congrArg some (ofInt_add (by omega) hy)) mem
  have q := p.walk.alu (ns:=[16*a,4096]) (w:=16*(a+256)) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have q := q.alu (ns:=[16*(a+256),14336]) (w:=ind (a+256 < 896)) h rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by decide)]; unfold ind; split_ifs <;> omega)
  have q := q.branch (w:=ind (a+256 < 896)) h rfl rfl rfl
  rw [show (if ind (a+256 < 896) = 0 then 178+1 else 117) =
    (if a+256 < 896 then 117 else 179) by simp [ind_eq]; split_ifs <;> omega] at q
  exact ⟨_,(p.silent q).keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

theorem short (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = c)
    (hx : t.2.1.val < C.rows c r) (ha : a < 896)
    (p : Trace (t:=t) T i k 117 (shortRegs (output C c r t.2.1.val) a)) :
    End (t:=t) T i := by
  induction depth : 896-a using Nat.strong_induction_on generalizing a k with
  | ind n ih =>
    obtain ⟨k,q⟩ := short_step H h hc hr hj hx ha p
    by_cases lt : a+256 < 896
    · rw [ite_eq_left lt] at q
      exact ih (896-(a+256)) (by omega) lt q rfl
    rw [ite_eq_right lt] at q
    exact jump_exit h q rfl rfl

end Lachesis.Dispatch.Combine.Static
