import Kernels.AllReduce.Push.MathPair

/-! # Adding the ranks and rounding the eight results -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow Lachesis.Float
open Poll (lookup_ne lookup_head)

variable {L : Type} {e : Env Reg L} {good : StepOut L → Prop} {T : Track e good}
    {i j pc m : ℕ} {b c : Regs} {rs : List (ℕ × StepOut L)}
    {V : ℕ → ℕ → ℕ}

private theorem add_pairs (h : OfText e text.line Site.pushEnd 0) (p : T.Walk i j 398 m b rs)
    (hv : ∀ q<8, ∀ d<4, b.lookup (136+4*q+d) = some (V q d)) :
    ∃ c, T.Walk i (j+160) 558 m c rs ∧ Defined b c 342 534 ∧
      ∀ R, Snapshot c 534 R → ∀ q < 8, AddRank R q := by
  have loop (k : ℕ) (hk : k ≤ 32) :
      ∃ c, T.Walk i (j+5*k) (398+5*k) m c rs ∧ Defined b c 342 (342+6*k) ∧
        ∀ R, Snapshot c (342+6*k) R → ∀ q, ∀ d < 4, 4*q+d < k → AddPair R q d := by
    induction k with
    | zero => exact ⟨b,p,⟨fun _ _ => rfl,by intros; omega⟩,by intros; omega⟩
    | succ k ih =>
      obtain ⟨c,r,defs,proved⟩ := ih (by omega)
      have hq : k/4 < 8 := by omega
      have hd : k%4 < 4 := by omega
      have src := hv (k/4) hq (k%4) hd
      rw [show 398+5*k = 398+20*(k/4)+5*(k%4) by omega] at r
      rw [show 342+6*k = 342+24*(k/4)+6*(k%4) by omega] at defs proved
      obtain ⟨d,w,vals,got⟩ := add_pair h hq hd r ((defs.old _ (by omega)).trans src) defs.new
      rw [show 398+20*(k/4)+5*(k%4)+5=398+5*(k+1) by omega,
        show j+5*k+5=j+5*(k+1) by omega] at w
      rw [show 342+24*(k/4)+6*(k%4)+6=342+6*(k+1) by omega] at vals got
      refine ⟨d,w,defs.join vals (by omega),?_⟩
      intro R hr q l hl hk'
      by_cases eq : 4*q+l=k
      · rw [show q=k/4 by omega,show l=k%4 by omega]; exact got R hr
      exact proved R (vals.before (by omega) hr) q l hl (by omega)
  obtain ⟨c,r,defs,proved⟩ := loop 32 le_rfl
  refine ⟨c,r,defs,?_⟩
  intro R hr q hq
  constructor <;> exact proved R hr _ _ (by decide) (by omega)

private theorem immediate (b : Regs) (xs : List ℕ) :
    vals 0 b (xs.map Src.imm) = some xs := by
  induction xs <;> simp_all [vals,opd]

/-- PC 558–565 and 566–573 follow the same pattern of eight unary
operations, the first with an extra literal zero. -/
private theorem eight (h : OfText e text.line Site.pushEnd 0)
    {dst : ℕ} {op : AluOp} (src : ℕ → ℕ) (tail : List ℕ)
    (p : T.Walk i j pc m c rs) (defs : Defined b c 342 dst)
    (live : pc+8 ≤ Site.pushEnd) (range : ∀ k<8, 342 ≤ src k ∧ src k < dst)
    (line : ∀ k<8, text.line (pc+k) =
      (none,.alu op (dst+k) (.reg (src k)::tail.map Src.imm)))
    (arity : tail.length+1 = op.arity) (ok : op.supports AluOp.bounded) :
    ∃ d, T.Walk i (j+8) (pc+8) m d rs ∧ Defined c d dst (dst+8) ∧
      ∀ R, Snapshot d (dst+8) R → ∀ k<8, op.gives (R (src k)::tail) (R (dst+k)) := by
  suffices loop : ∀ n ≤ 8, ∃ d, T.Walk i (j+n) (pc+n) m d rs ∧ Defined c d dst (dst+n) ∧
      ∀ R, Snapshot d (dst+n) R → ∀ k<n, op.gives (R (src k)::tail) (R (dst+k)) from loop 8 le_rfl
  intro n hn
  induction n with
  | zero => exact ⟨c,p,⟨fun _ _ => rfl,by intros; omega⟩,by intros; omega⟩
  | succ n ih =>
    obtain ⟨d,q,ds,done⟩ := ih (by omega)
    obtain ⟨lo,hi⟩ := range n hn
    obtain ⟨v,hv⟩ := defs.new _ lo hi
    obtain ⟨y,hy,r⟩ := q.float (ns:=v::tail) h (Nat.blt_eq.mpr (by omega)) (line n hn)
      (by simp only [vals,opd,ds.old _ hi,hv,immediate]) (by simp [arity]) ok
    have more : Defined d ((dst+n,y)::d) (dst+n) (dst+(n+1)) := by
      refine ⟨fun _ h => lookup_ne (by omega),?_⟩
      intro k hk h'
      rw [show k=dst+n by omega]
      exact ⟨y,lookup_head⟩
    refine ⟨_,r,ds.join more (by omega),?_⟩
    intro R hr k hk
    have prev := more.before (by omega) hr
    rcases (Nat.le_of_lt_succ hk).lt_or_eq with lt|rfl
    · exact done R prev k lt
    rw [prev _ (by omega),ds.old _ hi,hv,hr _ (by omega),lookup_head]
    exact hy

theorem add (h : OfText e text.line Site.pushEnd 0) (p : T.Walk i j 398 m b rs)
    (hv : ∀ q<8, ∀ d<4, b.lookup (136+4*q+d) = some (V q d)) :
    ∃ c, T.Walk i (j+176) 574 m c rs ∧ Defined b c 342 550 ∧
      ∀ R, Snapshot c 550 R → PushData R ∧ PushNarrow R := by
  obtain ⟨c,q,defs,proved⟩ := add_pairs h p hv
  obtain ⟨d,r,added,plus⟩ := eight (op:=.flt .add f32 1 .rn true false) h
    (fun k => 513+6*(k/2)+2*(k%2)) [0] q defs (by decide) (by intros; omega)
    (by intro k hk; interval_cases k <;> rfl) rfl (by decide)
  obtain ⟨f,s,nar,narrow⟩ := eight (op:=.fcvt (.flt f32) bf16 1 1 .rn false false false) h
    (fun k => 534+k) [] r (defs.join added (by decide)) (by decide) (by intros; omega)
    (by intro k hk; interval_cases k <;> rfl) rfl (by decide)
  refine ⟨f,s,(defs.join added (by decide)).join nar (by decide),?_⟩
  intro R hr
  have h₂ := nar.before (by decide) hr
  have a := proved R (added.before (by decide) h₂)
  have b := plus R h₂
  have c := narrow R hr
  exact ⟨⟨a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),
    a 4 (by decide),a 5 (by decide),a 6 (by decide),a 7 (by decide),
    b 0 (by decide),b 1 (by decide),b 2 (by decide),b 3 (by decide),
    b 4 (by decide),b 5 (by decide),b 6 (by decide),b 7 (by decide)⟩,
    ⟨c 0 (by decide),c 1 (by decide),c 2 (by decide),c 3 (by decide),
     c 4 (by decide),c 5 (by decide),c 6 (by decide),c 7 (by decide)⟩⟩

end Lachesis.AllReduce.Push
