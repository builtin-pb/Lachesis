import Kernels.AllReduce.Code
import Kernels.AllReduce.PushData
import Kernels.AllReduce.Poll.Read

/-! # The sign check before each send

One four-instruction diamond applies to both sites, to all eight
bf16 numbers. The temporary registers can be discarded at every join. -/

namespace Lachesis.AllReduce
open Front Lachesis.Flow Lachesis.Float

variable {L : Type} {e : Env Reg L} {good : StepOut L → Prop} {T : Track e good}
    {i j pc m x : ℕ} {b b' : Regs} {rs : List (ℕ × StepOut L)} {V : ℕ → ℕ}

theorem Track.Walk.select (p : T.Walk i j pc m b rs)
    (keep : ∀ y v, b'.lookup y = some v → b.lookup y = some v) : T.Walk i j pc m b' rs :=
  ⟨p.path,p.here.pc,p.here.mt,fun y v h => p.here.kn (keep y v h),trivial⟩

namespace Push
open Poll (lookup_ne lookup_head)

def normalized (x : ℕ) (V : ℕ → ℕ) (b : Regs) : Regs :=
  (x+7,sent (V 7))::(x+6,sent (V 6))::(x+5,sent (V 5))::(x+4,sent (V 4))::
  (x+3,sent (V 3))::(x+2,sent (V 2))::(x+1,sent (V 1))::(x,sent (V 0))::b

private theorem check_text (start : pc=44 ∧ x=49 ∨ pc=589 ∧ x=556) {k : ℕ} (hk : k<8) :
    let p := pc+4*k
    let y := x+8+2*k
    text.line p = (none,.alu (.setp .ne 16 false) y [.reg (x+k),.imm 32768]) ∧
    text.line (p+1) = (some (y,true),.bra (p+4)) ∧
    text.line (p+2) = (none,.alu .mov (y+1) [.imm 0]) ∧
    text.line (p+3) = (none,.alu (.fcvt (.flt f32) bf16 1 1 .rn false false false)
      (x+k) [.reg (y+1)]) := by
  rcases start with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem check (h : OfText e text.line Site.pushEnd 0) {k v : ℕ}
    (start : pc=44 ∧ x=49 ∨ pc=589 ∧ x=556) (hk : k<8) (hw : v < 2^16)
    (p : T.Walk i j (pc+4*k) m b rs) (hx : b.lookup (x+k) = some v) :
    ∃ a d, T.Walk i a (pc+4*(k+1)) m d rs ∧ a ≤ j+4 ∧
      d.lookup (x+k) = some (sent v) ∧
      ∀ y, y < x+8 → y ≠ x+k → d.lookup y = b.lookup y := by
  obtain ⟨l0,l1,l2,l3⟩ := check_text start hk
  let z := (AluOp.setp .ne 16 false).apply [v,32768]
  have hz : (AluOp.setp .ne 16 false).gives [v,32768] z :=
    (gives_apply rfl).mpr rfl
  have p := p.alu (w:=z) (ns:=[v,32768]) h (Nat.blt_eq.mpr (by unfold Site.pushEnd; omega))
    l0 (by simp only [vals,opd,hx]) rfl rfl rfl
  have p := p.branch h (Nat.blt_eq.mpr (by unfold Site.pushEnd; omega)) l1 lookup_head
  rw [show pc+4*(k+1) = pc+4*k+4 by omega]
  by_cases zero : z=0
  · rw [ite_eq_left zero] at p
    have p := p.alu (w:=0) (ns:=[0]) h (Nat.blt_eq.mpr (by unfold Site.pushEnd; omega))
      l2 rfl rfl rfl rfl
    obtain ⟨u,hu,p⟩ := p.float (ns:=[0]) h (Nat.blt_eq.mpr (by unfold Site.pushEnd; omega))
      l3 (by simp only [vals,opd,lookup_head]) rfl (by decide)
    have eq : u = sent v := sent_of_branch hw hz (.inr ⟨zero,0,rfl,hu⟩)
    refine ⟨_,_,p,le_rfl,by rw [lookup_head,eq],?_⟩
    intro y hy ne
    rw [lookup_ne ne,lookup_ne (by omega),lookup_ne (by omega)]
  · rw [ite_eq_right zero] at p
    have eq : v = sent v := sent_of_branch hw hz (.inl ⟨zero,rfl⟩)
    refine ⟨_,_,p,by omega,by rw [lookup_ne (by omega),hx,←eq],?_⟩
    intro y hy ne
    exact lookup_ne (by omega)

/-- Keep exactly the normalized numbers and the caller's low registers. -/
theorem normalize (h : OfText e text.line Site.pushEnd 0) (p : T.Walk i j pc m b rs)
    (start : pc=44 ∧ x=49 ∨ pc=589 ∧ x=556)
    (hv : ∀ k<8, b.lookup (x+k) = some (V k)) (lt : ∀ k<8, V k < 2^16)
    (keep : ∀ y v, b'.lookup y = some v → y < x ∧ b.lookup y = some v) :
    ∃ a, T.Walk i a (pc+32) m (normalized x V b') rs ∧ a ≤ j+32 := by
  have loop (k : ℕ) (hk : k≤8) : ∃ a d,
      T.Walk i a (pc+4*k) m d rs ∧ a ≤ j+4*k ∧
      (∀ l<8, d.lookup (x+l) = some (if l<k then sent (V l) else V l)) ∧
      ∀ y, y<x → d.lookup y = b.lookup y := by
    induction k with
    | zero =>
      exact ⟨_,_,p,le_rfl,fun l hl => by simpa using hv l hl,fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨a,d,q,ha,hd,old⟩ := ih (by omega)
      obtain ⟨c,f,r,hc,new,same⟩ := check h start hk (lt k hk) q
        (by simpa only [lt_self_iff_false,ite_false] using hd k hk)
      refine ⟨c,f,r,by omega,?_,fun y hy => (same y (by omega) (by omega)).trans (old y hy)⟩
      intro l hl
      by_cases hlk : l=k
      · subst l; rwa [ite_eq_left (Nat.lt_succ_self _)]
      rw [same _ (by omega) (by omega), hd l hl]
      split_ifs <;> first | rfl | omega
  obtain ⟨a,d,q,ha,out,old⟩ := loop 8 le_rfl
  have val (l : ℕ) (hl : l<8) : d.lookup (x+l) = some (sent (V l)) := by
    rw [out l hl,ite_eq_left hl]
  refine ⟨a,q.select ?_,ha⟩
  intro y v hit
  by_cases range : x ≤ y ∧ y < x+8
  · obtain ⟨l,hl,rfl⟩ : ∃ l<8, y=x+l := ⟨y-x,by omega,by omega⟩
    rw [val l hl]
    interval_cases l <;> simpa (disch:=omega) only [normalized,lookup_head,lookup_ne,Nat.add_zero] using hit
  unfold normalized at hit
  iterate 8 rw [lookup_ne (by omega)] at hit
  obtain ⟨low,eq⟩ := keep y v hit
  rw [old _ low,eq]

end Push
end Lachesis.AllReduce
