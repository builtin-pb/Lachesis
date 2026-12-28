import Kernels.FA4Backward.Steps
import Kernels.FA4Causal.Lanes
import Proofs.Kit.AluTotal
import Proofs.Kit.Realizable.Front.LayoutDecode

/-! # Postprocess, from 32 vector loads to 64 bf16 pairs

The two texts differ here only in PC and register numbers. Each thread
first multiplies in load order, two floats at once. The following unpack
and convert pairs visit the products backwards. Keep both tables indexed
in load order, including the choices made on NaNs. -/

namespace Lachesis.Backward.Post
open Front Lachesis.Flow
open Lachesis.Float (bf16 f32)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {S : Launches} {t : S.Thread} {A : Type} {p : Script A}
  {K : State → Prop} {f : List A} {l : List Record} {n m : Nat}

/-- The first `k` 64-bit registers of the loads, most recent first.
Load `j` writes words `2*j` and `2*j+1`. -/
def rawRegs (d : Nat) (raw : Nat → Nat) (k : Nat) : Regs :=
  (List.range k).reverse.map fun i => (d+i,raw i)

theorem rawRegs_succ (d : Nat) (raw : Nat → Nat) (k : Nat) :
    rawRegs d raw (k+1) = (d+k,raw k) :: rawRegs d raw k := by
  simp [rawRegs,List.range_succ]

/-- One 32-bit destination per 64-bit input. The first store reads the
first four registers on this list. -/
def converted (d : Nat) (r : Nat → Nat) : Regs :=
  (List.range 64).map fun i => (d+320-3*i,r i)

private theorem index_of_hit {d i v : Nat} {r : Nat → Nat}
    (hit : (converted d r).lookup i = some v) : ∃ j < 64, d+320-3*j = i ∧ r j = v := by
  have mem := Lachesis.Realizable.Layout.lookup_mem hit
  unfold converted at mem
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
  exact ⟨j,List.mem_range.mp hj,Prod.mk.inj eq⟩

/-- The operand of the shared store, indexed by the input register. -/
theorem converted_lookup (d : Nat) (r : Nat → Nat) (tail : Regs) {i : Nat} (hi : i < 64) :
    (converted d r ++ tail).lookup (d+320-3*i) = some (r i) := by
  rw [List.lookup_append]
  cases hit : (converted d r).lookup (d+320-3*i) with
  | some v =>
    obtain ⟨j,hj,eq,rfl⟩ := index_of_hit hit
    have : j = i := by omega
    subst j
    rfl
  | none =>
    have mem : (d+320-3*i,r i) ∈ converted d r := by
      unfold converted
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    exact ((bne_iff_ne.mp (List.lookup_eq_none_iff.mp hit _ mem)) rfl).elim

theorem converted_below (d : Nat) (r : Nat → Nat) (tail : Regs) {i : Nat} (hi : i < d+131) :
    (converted d r ++ tail).lookup i = tail.lookup i := by
  rw [List.lookup_append]
  cases hit : (converted d r).lookup i with
  | none => rfl
  | some v =>
    obtain ⟨j,hj,eq,_⟩ := index_of_hit hit
    omega

def ConvertTrace (scale : Nat) (raw y r : Nat → Nat) : Prop :=
  ∀ i < 64, (AluOp.flt .mul f32 2 .rn false false).gives
      [(AluOp.pack 32).apply [scale,scale],raw i] (y i) = true ∧
    (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives
      [bits (y i) 32 32,bits (y i) 0 32] (r i) = true

theorem ConvertTrace.lt {scale : Nat} {raw y r : Nat → Nat}
    (h : ConvertTrace scale raw y r) {i : Nat} (hi : i < 64) : r i < 2^32 :=
  (FA4Causal.V.halves (h i hi).2).2.2

/-- Scale is the first operand in both lanes. The second argument of the
conversion supplies the low half. -/
theorem ConvertTrace.converts {x : Grad} {raw y r : Nat → Nat}
    (h : ConvertTrace (Call.postScale x) raw y r) {i j : Nat} (hi : i < 64) (hj : j < 2) :
    Converts x (bits (raw i) (32*j) 32) (bits (r i) (16*j) 16) := by
  obtain ⟨hm,hc⟩ := h i hi
  have hs : Call.postScale x < 2^32 := by cases x <;> decide
  have pack : (AluOp.pack 32).gives [Call.postScale x,Call.postScale x]
      ((AluOp.pack 32).apply [Call.postScale x,Call.postScale x]) = true :=
    (gives_apply rfl).2 rfl
  obtain ⟨lo,up⟩ := FA4Causal.V.pack_parts pack
  have rep : bits ((AluOp.pack 32).apply [Call.postScale x,Call.postScale x]) (32*j) 32 =
      Call.postScale x := by
    interval_cases j
    · exact lo.trans (Nat.mod_eq_of_lt hs)
    exact up.trans (Nat.mod_eq_of_lt hs)
  have single := FA4Causal.V.two hm hj
  simp only [List.map_cons,List.map_nil,rep] at single
  obtain ⟨a,b,_⟩ := FA4Causal.V.halves hc
  refine ⟨bits (y i) (32*j) 32,single,?_⟩
  interval_cases j
  · exact a
  exact b

namespace Convert

private theorem lower {b : Regs} {r d v : Nat} (h : r < d) :
    ((d,v)::b).lookup r = b.lookup r := by
  simp only [List.lookup_cons,show (r == d) = false by simpa using h.ne]

private theorem current {b : Regs} {d v : Nat} : ((d,v)::b).lookup d = some v := by
  simp

private theorem source (d : Nat) (raw : Nat → Nat) (tail : Regs) {k i : Nat} (hi : i < k) :
    (rawRegs d raw k ++ tail).lookup (d+i) = some (raw i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rawRegs_succ,List.cons_append]
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt|eq
    · rw [lower (by omega),ih lt]
    subst i
    exact current

private theorem below (d : Nat) (raw : Nat → Nat) (tail : Regs) (k : Nat)
    {i : Nat} (hi : i < d) : (rawRegs d raw k ++ tail).lookup i = tail.lookup i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rawRegs_succ,List.cons_append,lower (by omega),ih]

private structure Lines (line : Nat → Flow.Line) (N pc d sc : Nat) : Prop where
  bound : pc+193 ≤ N
  earlier : sc < d
  pack : line pc = (none,.alu (.pack 32) (d+64) [.reg sc,.reg sc])
  mul : ∀ i < 64, line (pc+1+i) =
    (none,.alu (.flt .mul f32 2 .rn false false) (d+65+i) [.reg (d+64),.reg (d+i)])
  pair : ∀ i < 64, line (pc+65+2*i) =
    (none,.unpack 32 [d+129+3*i,d+130+3*i] (.reg (d+65+(63-i)))) ∧
    line (pc+65+2*i+1) =
    (none,.alu (.fcvt (.flt f32) bf16 2 1 .rn false false false) (d+131+3*i)
      [.reg (d+130+3*i),.reg (d+129+3*i)])

private theorem q : Lines finishQ.line 602 67 42 16 := by
  refine ⟨by decide,by decide,rfl,?_,?_⟩
  · intro i hi
    interval_cases i <;> rfl
  intro i hi
  interval_cases i <;> exact ⟨rfl,rfl⟩

private theorem kv : Lines finishKV.line 558 58 33 15 := by
  refine ⟨by decide,by decide,rfl,?_,?_⟩
  · intro i hi
    interval_cases i <;> rfl
  intro i hi
  interval_cases i <;> exact ⟨rfl,rfl⟩

/-- Both sweeps keep the earlier destinations and the registers below the
first temporary. An instruction's actual result goes into the table. -/
private theorem sweep {pc d w : Nat} {base : Regs} {dst : Nat → Nat} {R : Nat → Nat → Prop}
    (step : ∀ i < 64, ∀ b : Regs, (∀ j < d, b.lookup j = base.lookup j) → ∀ u : Nat,
      (∀ v, R i v → ∀ b' : Regs, b'.lookup (dst i) = some v →
        (∀ j < d, b'.lookup j = b.lookup j) →
        (∀ j < i, b'.lookup (dst j) = b.lookup (dst j)) →
        p.Walk t K u (pc+w*i+w) m b' f l) →
      p.Walk t K (u+w) (pc+w*i) m b f l)
    (k : Nat) (hk : k ≤ 64)
    (cont : ∀ (b : Regs) (r : Nat → Nat), (∀ i < d, b.lookup i = base.lookup i) →
      (∀ i < k, b.lookup (dst i) = some (r i) ∧ R i (r i)) →
      p.Walk t K n (pc+w*k) m b f l) :
    p.Walk t K (n+w*k) pc m base f l := by
  induction k generalizing n with
  | zero =>
    rw [Nat.mul_zero] at cont ⊢
    exact cont _ (fun _ => 0) (fun _ _ => rfl) (by intro i hi; omega)
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at cont
    rw [Nat.mul_succ,show n + (w*k+w) = n+w+w*k by omega]
    refine ih (n:=n+w) (by omega) ?_
    intro b r low done
    refine step k hk b low n ?_
    intro v hv b' here old earlier
    refine cont b' (fun j => if j = k then v else r j) (fun i hi => (old i hi).trans (low i hi)) ?_
    intro i hi
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt|eq
    · rw [ite_eq_right lt.ne,earlier i lt]
      exact done i lt
    subst i
    rw [ite_eq_left rfl]
    exact ⟨here,hv⟩

variable {line : Nat → Flow.Line} {N pc d sc scale : Nat}

private theorem run (tx : OfText (S.prog.env t) line N 0) (code : Lines line N pc d sc)
    (raw : Nat → Nat) {tail : Regs} (hs : tail.lookup sc = some scale)
    (ok : ∀ z ∈ tail, z.1 < d)
    (cont : ∀ y r, ConvertTrace scale raw y r →
      p.Walk t K n (pc+193) m (converted d r ++ tail) f l) :
    p.Walk t K (n+193) pc m (rawRegs d raw 64 ++ tail) f l := by
  have bound := code.bound
  have hs' := (below d raw tail 64 code.earlier).trans hs
  refine Go.alu (ns:=[scale,scale]) (w:=(AluOp.pack 32).apply [scale,scale]) tx
    (Nat.blt_eq.mpr (by omega)) code.pack (by simp only [vals,opd,hs']) rfl rfl rfl ?_
  refine sweep (p:=p) (t:=t) (pc:=pc+1) (n:=n+128) (w:=1) (d:=d+65) (dst:=fun i => d+65+i)
    (R:=fun i v => (AluOp.flt .mul f32 2 .rn false false).gives
      [(AluOp.pack 32).apply [scale,scale],raw i] v = true) ?_ 64 le_rfl ?_
  · intro i hi b low u next
    rw [one_mul] at next ⊢
    have h₁ := (low (d+64) (by omega)).trans current
    have h₂ : b.lookup (d+i) = some (raw i) := by
      rw [low _ (by omega),lower (by omega),source d raw tail hi]
    refine Go.any (ns:=[(AluOp.pack 32).apply [scale,scale],raw i]) tx
      (Nat.blt_eq.mpr (by omega)) (code.mul i hi)
      (by simp only [vals,opd,h₁,h₂]) rfl (AluOp.exists_result _ (by decide) _) ?_
    intro v hv
    exact next v hv _ current (fun j hj => lower (by omega)) (fun j hj => lower (by omega))
  intro products y low prod
  refine sweep (p:=p) (t:=t) (pc:=pc+65) (n:=n) (w:=2) (d:=d+129) (dst:=fun i => d+131+3*i)
    (R:=fun i v => (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives
      [bits (y (63-i)) 32 32,bits (y (63-i)) 0 32] v = true) ?_ 64 le_rfl ?_
  · intro i hi b prev u next
    obtain ⟨splitLine,convertLine⟩ := code.pair i hi
    have get := (prev (d+65+(63-i)) (by omega)).trans (prod (63-i) (by omega)).1
    refine Go.unpack (v:=y (63-i)) tx (Nat.blt_eq.mpr (by omega)) splitLine get ?_
    have lo : ((d+130+3*i,bits (y (63-i)) 32 32)::(d+129+3*i,bits (y (63-i)) 0 32)::b).lookup
        (d+129+3*i) = some (bits (y (63-i)) 0 32) := by
      rw [lower (by omega),current]
    refine Go.any (ns:=[bits (y (63-i)) 32 32,bits (y (63-i)) 0 32]) tx
      (Nat.blt_eq.mpr (by omega)) convertLine (by simp only [vals,opd,current,lo])
      rfl (AluOp.exists_result _ (by decide) _) ?_
    intro v hv
    refine next v hv _ current ?_ ?_
    · intro j hj
      rw [lower (by omega),lower (by omega),lower (by omega)]
    intro j hj
    rw [lower (by omega),lower (by omega),lower (by omega)]
  intro b r old done
  have trace : ConvertTrace scale raw y (fun i => r (63-i)) := by
    intro i hi
    refine ⟨(prod i hi).2,?_⟩
    simpa only [show 63-(63-i) = i by omega] using (done (63-i) (by omega)).2
  intro s h
  refine cont y _ trace s ⟨h.pc,h.mt,?_,h.rest⟩
  intro i v hit
  apply h.kn
  rw [List.lookup_append] at hit
  cases hv : (converted d (fun j => r (63-j))).lookup i with
  | some w =>
    rw [hv] at hit
    cases hit
    obtain ⟨j,hj,rfl,rfl⟩ := index_of_hit hv
    rw [show d+320-3*j = d+131+3*(63-j) by omega]
    exact (done (63-j) (by omega)).1
  | none =>
    rw [hv] at hit
    have keep : tail.lookup i = some v := hit
    have hi : i < d := ok _ (Lachesis.Realizable.Layout.lookup_mem keep)
    rw [old _ (by omega),low _ (by omega),lower (by omega),below d raw tail 64 hi,keep]

end Convert

/-- Q PCs 67–259. -/
theorem convertQ (tx : OfText (S.prog.env t) finishQ.line 602 0)
    (raw : Nat → Nat) {tail : Regs} {scale : Nat} (hs : tail.lookup 16 = some scale)
    (ok : ∀ z ∈ tail, z.1 < 42)
    (cont : ∀ y r, ConvertTrace scale raw y r →
      p.Walk t K n 260 m (converted 42 r ++ tail) f l) :
    p.Walk t K (n+193) 67 m (rawRegs 42 raw 64 ++ tail) f l :=
  Convert.run tx Convert.q raw hs ok cont

/-- K and V PCs 58–250. -/
theorem convertKV (tx : OfText (S.prog.env t) finishKV.line 558 0)
    (raw : Nat → Nat) {tail : Regs} {scale : Nat} (hs : tail.lookup 15 = some scale)
    (ok : ∀ z ∈ tail, z.1 < 33)
    (cont : ∀ y r, ConvertTrace scale raw y r →
      p.Walk t K n 251 m (converted 33 r ++ tail) f l) :
    p.Walk t K (n+193) 58 m (rawRegs 33 raw 64 ++ tail) f l :=
  Convert.run tx Convert.kv raw hs ok cont

end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.convertQ
#print axioms Lachesis.Backward.Post.convertKV
#print axioms Lachesis.Backward.Post.ConvertTrace.converts
