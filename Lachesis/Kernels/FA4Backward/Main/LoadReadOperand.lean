import Kernels.FA4Backward.Main.LoadReadReturns

/-! # A wait and an after-fence before each shared operand

The first phase also supplies the persistent planes to later tiles.
The reused planes have a second bound, the return of the current
page after the last corresponding product. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Load

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 300000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {i j k s q : Nat} {z : Feed} {b : Nat → Nat} {a : Act}


def Uses (D : Setup S) (t : S.Thread) (z : Feed) (i k : Nat) :=
  ∃ j, (Main.actions D t)[j]? = some after ∧
    z.pollAt false D t i < j ∧ j < site D t k ∧ (z = .kt → site D t 55 < j)

def Operand (D : Setup S) (t : S.Thread) (z : Feed) (i k : Nat) :=
  Uses D t z i k ∧ (i+1 < work D t → site D t k < z.sendAt false D t i 0)

theorem Selected.score_operand (h : Selected D t) (hs : s < work D t) (hi : i < 8) :
    Operand D t .q s (scoreAt s i) ∧ Uses D t .q 0 (scoreAt s i) := by
  obtain ⟨eq,eg0,_,sq,sg⟩ := head_words h.elect h.even
  cases s with
  | zero =>
    obtain ⟨min,_,max,endG,_⟩ := front_windows h.elect
    have use : Uses D t .q 0 (scoreAt 0 i) := by
      refine ⟨_,front_act h min,?_,?_,nofun⟩ <;> simp only [eq,scoreAt,site,↓reduceIte] <;> omega
    exact ⟨⟨use,by intro; rw [sq]; simp only [scoreAt,site,↓reduceIte]; omega⟩,use⟩
  | succ s =>
    obtain ⟨q,g,_,qs,gs,_⟩ := next_words h.elect h.even hs
    obtain ⟨fr,_,mx,_,_,_,_⟩ := next_windows h.elect s
    refine ⟨⟨⟨_,next_act h hs fr,?_,?_,nofun⟩,?_⟩,_,next_act h hs fr,?_,?_,nofun⟩
    all_goals simp only [eq,q,qs,scoreAt,site,Nat.add_one_ne_zero,↓reduceIte]
    all_goals intros; omega

theorem Selected.gv_operand (h : Selected D t) (hs : s < work D t) (hi : i < 8) :
    Operand D t .g s (gvAt s i) ∧ Uses D t .g 0 (gvAt s i) := by
  obtain ⟨eq,eg0,_,sq,sg⟩ := head_words h.elect h.even
  cases s with
  | zero =>
    obtain ⟨min,_,max,endG,_⟩ := front_windows h.elect
    have use : Uses D t .g 0 (gvAt 0 i) := by
      refine ⟨_,front_act h max,?_,?_,nofun⟩ <;> simp only [eg0,gvAt,site,↓reduceIte] <;> omega
    exact ⟨⟨use,by intro; rw [sg]; simp only [gvAt,site,↓reduceIte]; omega⟩,use⟩
  | succ s =>
    obtain ⟨q,g,_,qs,gs,_⟩ := next_words h.elect h.even hs
    obtain ⟨fr,_,mx,_,_,_,_⟩ := next_windows h.elect s
    refine ⟨⟨⟨_,next_act h hs mx,?_,?_,nofun⟩,?_⟩,_,next_act h hs mx,?_,?_,nofun⟩
    all_goals simp only [eg0,g,gs,gvAt,site,Nat.add_one_ne_zero,↓reduceIte]
    all_goals intros; omega

theorem Selected.dv_operand (h : Selected D t) (hs : s < work D t) (hi : i < 8) :
    Operand D t .g s (dvAt s i) ∧ Uses D t .g 0 (dvAt s i) := by
  obtain ⟨eq,eg0,_,sq,sg⟩ := head_words h.elect h.even
  cases s with
  | zero =>
    obtain ⟨min,_,max,endG,_⟩ := front_windows h.elect
    have use : Uses D t .g 0 (dvAt 0 i) := by
      refine ⟨_,front_act h endG,?_,?_,nofun⟩ <;> simp only [eg0,dvAt,site,↓reduceIte] <;> omega
    exact ⟨⟨use,by intro; rw [sg]; simp only [dvAt,site,↓reduceIte]; omega⟩,use⟩
  | succ s =>
    obtain ⟨q,g,_,qs,gs,_⟩ := next_words h.elect h.even hs
    obtain ⟨fr,_,mx,_,_,_,_⟩ := next_windows h.elect s
    refine ⟨⟨⟨_,next_act h hs mx,?_,?_,nofun⟩,?_⟩,_,next_act h hs mx,?_,?_,nofun⟩
    all_goals simp only [eg0,g,gs,dvAt,site,Nat.add_one_ne_zero,↓reduceIte]
    all_goals intros; omega

theorem Selected.dk_operand (h : Selected D t) (hs : s < work D t) (hi : i < 8) :
    Operand D t .qt s (dkAt D t s i) := by
  by_cases step : s+1 < work D t
  · obtain ⟨_,_,p,_,_,r⟩ := next_words h.elect h.even step
    obtain ⟨_,hit,_⟩ := next_windows h.elect s
    refine ⟨⟨_,next_act h step hit,?_,?_,nofun⟩,?_⟩
    all_goals simp only [p,r,dkAt,site,more,show s ≠ work D t-1 by omega,↓reduceIte]
    all_goals intros; omega
  have last : s+1 = work D t := by omega
  refine ⟨⟨_,last_act h last (last_windows h.elect s).1,?_,?_,nofun⟩,
    fun x => (step x).elim⟩
  · rw [last_word h.elect h.even last]
    unfold site; omega
  unfold dkAt more site
  split <;> omega

theorem Selected.dq_operand (h : Selected D t) (hs : s < work D t) (hi : i < 8) (hq : q < 2) :
    Uses D t .kt 0 (dqAt D t s q i) := by
  obtain ⟨_,_,p,_⟩ := head_words h.elect h.even
  by_cases step : s+1 < work D t
  · obtain ⟨_,_,_,_,_,hit,_⟩ := next_windows h.elect s
    refine ⟨_,next_act h step hit,?_,?_,by intros; unfold site; omega⟩
    · rw [p]; unfold site; omega
    unfold dqAt more site
    split <;> omega
  have last : s+1 = work D t := by omega
  refine ⟨_,last_act h last (last_windows h.elect s).2,?_,?_,by intros; unfold site; omega⟩
  · rw [p]; unfold site; omega
  unfold dqAt more site
  split <;> omega

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.Selected.dk_operand
