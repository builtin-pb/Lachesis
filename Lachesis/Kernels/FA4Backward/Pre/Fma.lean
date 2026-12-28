import Kernels.FA4Backward.Pre.Dependents

/-! # The eight dot products of one preprocess thread

PCs 158–221 split the load registers into halves, in reverse order by
word and row. PC 222 supplies a common zero. Each following triple widens
two halves and accumulates their product. The rows run forwards on even
elements and backwards on odd ones. Only eight results are still needed
at the first shuffle. -/

namespace Lachesis.Backward.Pre
open Front Lachesis.Flow
open Lachesis.Float (bf16 f32)
open FA4Causal (G)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {S : Launches} {D : Setup S} {t : S.Thread} {A : Type} {p : Script A}
  {K : State → Prop} {f : List A} {l : List Record} {n m : Nat}

def Answer.half (a : Answer) (u : Nat) := bits (a.word (u/2)) (u%2*16) 16

/-- Row `j` after `u` products. No assumption on the loaded bits. -/
def FmaTrace (x : Inputs) (r : Nat → Nat → Nat) : Prop :=
  ∀ j < 8, r j 0 = 0 ∧ ∀ u < 8, ∃ a b,
    Widen ((x.o j).half u) a ∧ Widen ((x.g j).half u) b ∧
    G .fma [a,b,r j u] (r j (u+1))

def fmaRegs (r : Nat → Nat → Nat) : Regs :=
  [(517,r 0 8),(514,r 1 8),(511,r 2 8),(508,r 3 8),
   (505,r 4 8),(502,r 5 8),(499,r 6 8),(496,r 7 8)]

namespace Fma

private theorem lower {b : Regs} {r d v : Nat} (h : r < d) :
    ((d,v)::b).lookup r = b.lookup r := by
  simp only [List.lookup_cons,show (r == d) = false by simpa using h.ne]

private theorem current {b : Regs} {d v : Nat} : ((d,v)::b).lookup d = some v := by
  simp

/-! ## The 64 unpack instructions -/

private def src (i : Nat) := 72 + 16*(7-i%8) + (3-i%32/8) + 7*(i/32)

private def word (x : Inputs) (i : Nat) :=
  ((if i < 32 then x.o else x.g) (7-i%8)).word (3-i%32/8)

private theorem unpack_line {i : Nat} (hi : i < 64) :
    prepare.line (158+i) = (none,.unpack 16 [199+2*i,200+2*i] (.reg (src i))) := by
  interval_cases i <;> rfl

private theorem source (x : Inputs) (tail : Regs) {i : Nat} (hi : i < 64) :
    (x.regs ++ tail).lookup (src i) = some (word x i) := by
  interval_cases i <;> rfl

private theorem unpack16 {b : Regs} {pc d e v : Nat} {a : Src Reg}
    (tx : OfText (S.prog.env t) prepare.line 573 0)
    (hp : Nat.blt pc 573 = true) (hc : prepare.line pc = (none,.unpack 16 [d,e] a))
    (ha : opd 0 b a = some v)
    (cont : p.Walk t K n (pc+1) m ((e,bits v 16 16)::(d,bits v 0 16)::b) f l) :
    p.Walk t K (n+1) pc m b f l := by
  refine Go.silent (pc':=pc+1) tx hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,⟨[],[]⟩,((s.set d (bits v 0 16)).set e (bits v 16 16)).adv,
      by rw [Instr.step,hs.kn.opd tx ha]; rfl⟩) ?_
  rintro s r z hs ⟨_,_,step⟩
  rw [Instr.step,hs.kn.opd tx ha] at step
  cases step
  exact ⟨rfl,_,((hs.set _ _).set _ _).next,cont⟩

private def Split (x : Inputs) (k : Nat) (b : Regs) : Prop :=
  ∀ i < k, ∀ d < 2, b.lookup (199+2*i+d) = some (bits (word x i) (d*16) 16)

private theorem unpack (tx : OfText (S.prog.env t) prepare.line 573 0)
    (x : Inputs) (tail : Regs) (k : Nat) (hk : k ≤ 64)
    (cont : ∀ b : Regs, (∀ r < 199, b.lookup r = (x.regs ++ tail).lookup r) →
      Split x k b → p.Walk t K n (158+k) m b f l) :
    p.Walk t K (n+k) 158 m (x.regs ++ tail) f l := by
  induction k generalizing n with
  | zero => exact cont _ (fun _ _ => rfl) (by intro i hi; omega)
  | succ k ih =>
    rw [show n + k.succ = n+1+k by omega]
    refine ih (n:=n+1) (by omega) ?_
    intro b old done
    have hi : k < 64 := hk
    have hs : src k < 199 := by unfold src; omega
    refine unpack16 tx (Nat.blt_eq.mpr (by omega)) (unpack_line hi)
      (v:=word x k) ((old _ hs).trans (source x tail hi)) ?_
    refine cont _ ?_ ?_
    · intro r hr
      rw [lower (by omega),lower (by omega),old r hr]
    intro i hi d hd
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt|eq
    · rw [lower (by omega),lower (by omega),done i lt d hd]
    subst i
    interval_cases d
    · rw [Nat.add_zero,lower (by omega),current]
    · rw [show 199+2*k+1 = 200+2*k by omega,current]

/-! ## The mixed FMA schedule -/

private def slot (j u : Nat) := 8*u + if u%2 = 0 then j else 7-j
private def strand (k : Nat) := if k/8%2 = 0 then k%8 else 7-k%8
private def pair (k : Nat) := 8*(3-k/8/2) + (7-strand k)
private def first (k : Nat) := 199 + 2*pair k + k/8%2
private def dest (k : Nat) := 328 + 3*k
private def prior (k : Nat) := slot (strand k) (k/8-1)
private def acc (k : Nat) := if k < 8 then 327 else dest (prior k)

private theorem lines {k : Nat} (hk : k < 64) :
    prepare.line (223+3*k) =
      (none,.alu (.fcvt (.flt bf16) f32 1 1 .rn false false false)
        (dest k+1) [.reg (first k)]) ∧
    prepare.line (223+3*k+1) =
      (none,.alu (.fcvt (.flt bf16) f32 1 1 .rn false false false)
        (dest k+2) [.reg (first k+64)]) ∧
    prepare.line (223+3*k+1+1) =
      (none,.alu (.flt .fma f32 1 .rn false false)
        (dest k) [.reg (dest k+1),.reg (dest k+2),.reg (acc k)]) := by
  interval_cases k <;> exact ⟨rfl,rfl,rfl⟩

private theorem halves {x : Inputs} {b : Regs} (done : Split x 64 b)
    {k : Nat} (hk : k < 64) :
    b.lookup (first k) = some ((x.o (strand k)).half (k/8)) ∧
    b.lookup (first k+64) = some ((x.g (strand k)).half (k/8)) := by
  have hj : strand k < 8 := by unfold strand; split <;> omega
  have hp : pair k < 32 := by unfold pair; omega
  have lo := done (pair k) (by omega) (k/8%2) (by omega)
  have hi := done (pair k+32) (by omega) (k/8%2) (by omega)
  rw [word,ite_eq_left hp,show 7-pair k%8 = strand k by unfold pair; omega,
    show 3-pair k%32/8 = k/8/2 by unfold pair; omega] at lo
  rw [word,ite_eq_right (by omega),show 7-(pair k+32)%8 = strand k by unfold pair; omega,
    show 3-(pair k+32)%32/8 = k/8/2 by unfold pair; omega] at hi
  refine ⟨lo,?_⟩
  rw [show first k+64 = 199+2*(pair k+32)+k/8%2 by unfold first; omega]
  exact hi

private theorem earlier {k : Nat} (hk : ¬ k < 8) : prior k < k := by
  have hj : strand k < 8 := by unfold strand; split <;> omega
  unfold prior slot
  split <;> omega

private theorem first_small (k : Nat) : first k+64 < 327 := by
  unfold first pair
  omega

/-- The two fresh conversion registers are consumed immediately. Even
on a NaN, the following multiply-add uses those very words. -/
private theorem triple {k x y z : Nat} {b : Regs}
    (tx : OfText (S.prog.env t) prepare.line 573 0) (hk : k < 64)
    (hx : b.lookup (first k) = some x) (hy : b.lookup (first k+64) = some y)
    (hz : b.lookup (acc k) = some z)
    (cont : ∀ a c w, Widen x a → Widen y c → G .fma [a,c,z] w →
      ∀ b' : Regs, b'.lookup (dest k) = some w → (∀ i < dest k, b'.lookup i = b.lookup i) →
        p.Walk t K n (223+3*k+3) m b' f l) :
    p.Walk t K (n+3) (223+3*k) m b f l := by
  obtain ⟨l₀,l₁,l₂⟩ := lines hk
  have hy' := first_small k
  have hd : 328 ≤ dest k := Nat.le_add_right ..
  have hacc : acc k < dest k := by
    unfold acc
    split
    · omega
    next h => have := earlier h; unfold dest; omega
  refine Go.any (ns:=[x]) tx (Nat.blt_eq.mpr (by omega)) l₀
    (by simp only [vals,opd,hx]) rfl (AluOp.exists_result _ (by decide) _) ?_
  intro a ha
  have gy : ((dest k+1,a)::b).lookup (first k+64) = some y := by
    rw [lower (by omega),hy]
  refine Go.any (ns:=[y]) tx (Nat.blt_eq.mpr (by omega)) l₁
    (by simp only [vals,opd,gy]) rfl (AluOp.exists_result _ (by decide) _) ?_
  intro c hc
  have gx : ((dest k+2,c)::(dest k+1,a)::b).lookup (dest k+1) = some a := by
    rw [lower (by omega),current]
  have gz : ((dest k+2,c)::(dest k+1,a)::b).lookup (acc k) = some z := by
    rw [lower (by omega),lower (by omega),hz]
  refine Go.any (ns:=[a,c,z]) tx (Nat.blt_eq.mpr (by omega)) l₂
    (by simp only [vals,opd,gx,current,gz]) rfl (AluOp.exists_result _ (by decide) _) ?_
  intro w hw
  refine cont a c w ha hc hw _ current ?_
  intro i hi
  rw [lower hi,lower (by omega),lower (by omega)]

private def incoming (r : Nat → Nat) (k : Nat) := if k < 8 then 0 else r (prior k)

private def Product (x : Inputs) (r : Nat → Nat) (k : Nat) : Prop :=
  ∃ a b, Widen ((x.o (strand k)).half (k/8)) a ∧ Widen ((x.g (strand k)).half (k/8)) b ∧
    G .fma [a,b,incoming r k] (r k)

private theorem unchanged (r : Nat → Nat) (w : Nat) {i k : Nat} (hi : i ≤ k) :
    incoming (fun j => if j = k then w else r j) i = incoming r i := by
  by_cases h : i < 8
  · simp only [incoming,ite_eq_left h]
  have ne : prior i ≠ k := ((earlier h).trans_le hi).ne
  simp only [incoming,ite_eq_right h,ite_eq_right ne]

/-- Keep the table of results in instruction order. This avoids reducing
lookups through a list of hundreds of registers at every step. -/
private theorem run (tx : OfText (S.prog.env t) prepare.line 573 0)
    {x : Inputs} {base : Regs} (hs : Split x 64 base) (k : Nat) (hk : k ≤ 64)
    (cont : ∀ (b : Regs) (r : Nat → Nat),
      (∀ i < 328, b.lookup i = ((327,0)::base).lookup i) →
      (∀ i < k, b.lookup (dest i) = some (r i)) →
      (∀ i < k, Product x r i) → p.Walk t K n (223+3*k) m b f l) :
    p.Walk t K (n+3*k) 223 m ((327,0)::base) f l := by
  induction k generalizing n with
  | zero =>
    exact cont _ (fun _ => 0) (fun _ _ => rfl) (by intro i hi; omega) (by intro i hi; omega)
  | succ k ih =>
    rw [show n + 3*k.succ = n+3+3*k by omega]
    refine ih (n:=n+3) (by omega) ?_
    intro b r low stored done
    have hi : k < 64 := hk
    obtain ⟨ho,hg⟩ := halves hs hi
    have ht := first_small k
    have h₀ : b.lookup (first k) = some ((x.o (strand k)).half (k/8)) := by
      rw [low _ (by omega),lower (by omega),ho]
    have h₁ : b.lookup (first k+64) = some ((x.g (strand k)).half (k/8)) := by
      rw [low _ (by omega),lower ht,hg]
    have h₂ : b.lookup (acc k) = some (incoming r k) := by
      by_cases h : k < 8
      · simp only [acc,incoming,ite_eq_left h,low 327 (by decide),current]
      simp only [acc,incoming,ite_eq_right h,stored _ (earlier h)]
    refine triple tx hi h₀ h₁ h₂ ?_
    intro a c w ha hc hw b' here old
    refine cont b' (fun j => if j = k then w else r j) ?_ ?_ ?_
    · intro i hi
      rw [old _ (by unfold dest; omega),low i hi]
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt|eq
      · rw [ite_eq_right lt.ne,old _ (by unfold dest; omega),stored i lt]
      subst i
      rw [ite_eq_left rfl,here]
    intro i hi
    simp only [Product,unchanged r w (Nat.le_of_lt_succ hi)]
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt|eq
    · simp only [ite_eq_right lt.ne]
      exact done i lt
    subst i
    simp only
    exact ⟨a,c,ha,hc,hw⟩

/-! ## Expose just the eight chains and their last registers -/

private def rows (r : Nat → Nat) (j u : Nat) :=
  if u = 0 then 0 else r (slot j (u-1))

private theorem order : ∀ j < 8, ∀ u < 8, slot j u < 64 ∧
    strand (slot j u) = j ∧ slot j u / 8 = u ∧ (slot j u < 8 ↔ u = 0) := by
  decide +kernel

private theorem trace {x : Inputs} {r : Nat → Nat} (done : ∀ i < 64, Product x r i) :
    FmaTrace x (rows r) := by
  intro j hj
  refine ⟨rfl,?_⟩
  intro u hu
  obtain ⟨hk,hj',hu',zero⟩ := order j hj u hu
  have h := done _ hk
  unfold Product incoming prior at h
  rw [hj',hu',if_congr zero rfl rfl] at h
  exact h

theorem member {b : Regs} {i v : Nat} (hit : b.lookup i = some v) : (i,v) ∈ b := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

private theorem range_input {x : Inputs} {i v : Nat} (hit : x.regs.lookup i = some v) :
    72 ≤ i ∧ i ≤ 194 := by
  have h := member hit
  unfold Inputs.regs at h
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_reverse,List.mem_range] at hj
  simp only [vectorRegs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

private theorem results {b : Regs} {r : Nat → Nat} (stored : ∀ i < 64, b.lookup (dest i) = some (r i))
    {i v : Nat} (hit : (fmaRegs (rows r)).lookup i = some v) : b.lookup i = some v := by
  have h := member hit
  simp only [fmaRegs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h
  all_goals cases h
  · exact stored 63 (by decide)
  · exact stored 62 (by decide)
  · exact stored 61 (by decide)
  · exact stored 60 (by decide)
  · exact stored 59 (by decide)
  · exact stored 58 (by decide)
  · exact stored 57 (by decide)
  · exact stored 56 (by decide)

end Fma

theorem saved_range (D : Setup S) (t : S.Thread) (u v : Nat) :
    ∀ z ∈ saved D t u v, z.1 < 72 ∨ 194 < z.1 ∧ z.1 < 199 := by
  simp [saved,afterLog,startRegs,Entry.preRegs,Entry.buf,Entry.xyz]

/-- PCs 158–414, including the successful execution of every silent
instruction. `tail` can be the registers retained by `dependents`. -/
theorem fma (h : Active D t) (x : Inputs) {tail : Regs}
    (ok : ∀ z ∈ tail, z.1 < 72 ∨ 194 < z.1 ∧ z.1 < 199)
    (cont : ∀ r, FmaTrace x r → p.Walk t K n 415 m (fmaRegs r ++ tail) f l) :
    p.Walk t K (n+257) 158 m (x.regs ++ tail) f l := by
  have tx := D.preText t h.launch
  refine Fma.unpack (n:=n+192+1) tx x tail 64 le_rfl ?_
  intro base original split
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Fma.run (n:=n) tx split 64 le_rfl ?_
  intro b r low stored done s hs
  refine cont (Fma.rows r) (Fma.trace done) s ⟨hs.pc,hs.mt,?_,hs.rest⟩
  intro i v hit
  apply hs.kn
  rw [List.lookup_append] at hit
  cases hv : (fmaRegs (Fma.rows r)).lookup i with
  | some w =>
    rw [hv] at hit
    cases hit
    exact Fma.results stored hv
  | none =>
    rw [hv] at hit
    have old : tail.lookup i = some v := hit
    have hi : i < 72 ∨ 194 < i ∧ i < 199 := ok _ (Fma.member old)
    have miss : x.regs.lookup i = none := by
      refine Option.eq_none_iff_forall_ne_some.mpr ?_
      intro w hw
      have := Fma.range_input hw
      omega
    rw [low _ (by omega),Fma.lower (by omega),original _ (by omega),List.lookup_append,miss]
    exact old

end Lachesis.Backward.Pre

#print axioms Lachesis.Backward.Pre.fma
