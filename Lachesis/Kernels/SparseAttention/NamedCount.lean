import Kernels.SparseAttention.ShieldRound

/-! # The count register at each named barrier

The ID registers are in Shield's address table. Each count is an
immediate move just before the barrier, with one additional live
point for the fence at 2112. No branch targets those live points. -/

namespace Lachesis.SparseAttention.Named
open Front Lachesis.Flow Shield

def sites : List Nat := [179,415,517,1129,1536,1730,1921,2113]

private def noJump : Test := fun _ q _ _ tk =>
  !tk || !(2112::sites).any (Nat.beq q)

def Counts (s : State) : Prop :=
  (s.pc = 179 → s.regs 124 = some 64) ∧
  (s.pc = 415 → s.regs 407 = some 64) ∧
  (s.pc = 517 → s.regs 531 = some 128) ∧
  (s.pc = 1129 → s.regs 1494 = some 128) ∧
  (s.pc = 1536 → s.regs 1910 = some 128) ∧
  (s.pc = 1730 → s.regs 2119 = some 128) ∧
  (s.pc = 1921 → s.regs 2325 = some 128) ∧
  (s.pc = 2112 → s.regs 2467 = some 128) ∧
  (s.pc = 2113 → s.regs 2467 = some 128)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private theorem jump0 : thousand noJump 0 = true := by decide +kernel
private theorem jump1 : thousand noJump 1000 = true := by decide +kernel
private theorem jump2 : thousand noJump 2000 = true := by decide +kernel
private theorem jump3 : thousand noJump 3000 = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

theorem Counts.next {g : Guard Reg} {tk : Bool} (hc : Counts s)
    (h : Setup k d) (hp : 126 ≤ s.pc) (step : Shield.Step (env k d t) t s r z)
    (route : Route s z g tk) : Counts z := by
  obtain ⟨le,keep,_⟩ := next_goes h step.1
  have check := route.ok noJump (tested jump0 jump1 jump2 jump3 hp le)
  have prev {p : Nat} (eq : z.pc = p) (mem : p ∈ 2112::sites) : s.pc = p-1 := by
    have e : (2112::sites).any (Nat.beq z.pc) = true :=
      List.any_eq_true.mpr ⟨p,mem,nbeq.mpr eq⟩
    simp only [noJump,e,Bool.not_true,Bool.or_false,Bool.not_eq_true'] at check
    have := route.fall check
    omega
  have mov {a v p : Nat} (eq : z.pc = p) (mem : p ∈ 2112::sites)
      (lineAt : line (p-1) = (none,.alu .mov a [.imm v])) :
      z.regs a = some v := by
    rw [step.alu h (o := .mov) (a := a) (as := [.imm v]) (ns := [v])
      (by rw [prev eq mem]; exact lineAt) rfl rfl rfl]
    simp [TState.adv,TState.set,AluOp.apply]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intro eq
  all_goals try exact mov eq (by decide) rfl
  have pre : s.pc = 2112 := prev eq (by decide)
  rw [keep 2467 (by rw [pre]; decide +kernel)]
  exact hc.2.2.2.2.2.2.2.1 pre

theorem counts {m : Nat} {rs : List Rec} (h : Setup k d)
    (hs : At (fun _ => True) s 126 m (common t))
    (run : RunBy (Out (env k d t) t) s rs z) (last : z.pc < 3212) :
    Shield.Bound t z ∧ Counts z := by
  have start : Shield.Bound t s := Shield.start h hs
  have cnt : Counts s := by simp [Counts,hs.pc]
  clear hs
  induction rs generalizing s with
  | nil => cases run; exact ⟨start,cnt⟩
  | cons r rs ih =>
    obtain ⟨s',step,rest⟩ := run
    have next : s'.pc ≠ 3212 := by
      cases rs with
      | nil => cases rest; omega
      | cons =>
        obtain ⟨_,hn,_⟩ := rest
        have := (next_goes h hn.1.1).1
        omega
    obtain ⟨g,tk,route⟩ := along (next_goes h step.1.1).2.2 next
    exact ih rest (start.next h step.1 route) (cnt.next h start.pc step.1 route)

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.counts
