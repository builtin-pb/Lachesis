import Proofs.Snapshot.Fp4Gemm.Orders
import Proofs.Snapshot.Fp4Gemm.LedgerCalls
import Proofs.Snapshot.Fp8Gemm.Source

/-! # The steps and strips a call is of, and what stands at an access

`made_ring`: a line of the input ring is called in a step of the launch, by the loader or by the first CTA's MMA warp. `Stage.made_out`: a line
of the staging ring is called in a strip `V = 8i + k` of a cluster's turns. `place_at`: an access is an entry of the record of a place. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {p : Spot} {i k n : Nat}

/-- The lines that only steps have. -/
def stepLines : List Nat := ringLines ++ Stage.outLines ++ [734,753,754,757]

/-- **A line of the steps is called in a step.** -/
theorem made_step (line : p.pc ∈ stepLines) : Made t win p ↔ ∃ i < turns ℓ (pair t), ∃ k < (role t win).bodies ℓ, p = ⟨1,i,1,k,p.pc⟩ ∧
    (role t win).inStep (k = 1) p.pc := by
  obtain ⟨on,a,b,c,d⟩ := Role.Ok.each (P := fun r => ∀ q ∈ stepLines, q ∈ control ∧ r.inHead q = false ∧ r.inOpening q = false ∧ r.inClosing q = false ∧ r.inTail q = false)
    (by decide +kernel) (Host.kind_role t win) _ line
  rw [made_iff on]; simp [a,b,c,d]

/-! ## The input ring -/

/-- **The calls of the ring's lines**: the loads are the loader's, the reads and the commit the first CTA's MMA warp's, all of them the
elected lane's. -/
theorem made_ring (h : Host ℓ) (line : p.pc ∈ ringLines) : Made t win p ↔ ∃ N < turns ℓ (pair t) * steps ℓ, p = inStep ℓ N p.pc ∧
    (kind t = 5 ∧ (p.pc = 238 ∨ win ∧ p.pc ∈ ships) ∨ kind t = 4 ∧ rank t = 0 ∧ (p.pc ∈ [464,465,466,467] ∨ win ∧ (p.pc = 611 ∨ p.pc ∈ feeds))) := by
  have who (b : Bool) := Role.Ok.each (P := fun r => ∀ b, ∀ q ∈ ringLines, r.inStep b q ↔ r.w = 5 ∧ (q = 238 ∨ r.win ∧ q ∈ ships) ∨
    r.w = 4 ∧ r.rank = 0 ∧ (q ∈ [464,465,466,467] ∨ r.win ∧ (q = 611 ∨ q ∈ feeds))) (by decide +kernel) (Host.kind_role t win) b _ line
  dsimp only [role] at who
  constructor
  · intro made
    obtain ⟨i,hi,k,hk,e,yes⟩ := (made_step (List.mem_append_left _ (List.mem_append_left _ line))).mp made
    have yes := (who _).mp yes
    rw [bodies_steps (by omega)] at hk
    refine ⟨i * steps ℓ + k,?_,?_,yes⟩
    · calc i * steps ℓ + k < (i+1) * steps ℓ := by rw [Nat.succ_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hi
    · have := lap_step (ℓ := ℓ) (i := i) hk p.pc
      rw [Nat.div_add_mod] at this; rw [this]; exact e
  · rintro ⟨N,lt,e,yes⟩
    rw [e]
    exact (calls_step h (by omega) ((by decide : ∀ q ∈ ringLines, q ∈ control) _ line)).mpr ⟨lt,(who _).mpr yes⟩

/-! ## The staging ring -/

/-- Line `p` of strip `V` of all turns. -/
def Stage.strips (V p : Nat) : Spot := ⟨1,V/8,1,V%8,p⟩

/-- **The calls of the strips' lines.** -/
theorem Stage.made_out (line : p.pc ∈ outLines) :
    Made t win p ↔ ∃ V < 8 * turns ℓ (pair t), p = strips V p.pc ∧ kind t < 4 ∧ (p.pc ∈ shipping → kind t = 0) := by
  have who (b : Bool) := Role.Ok.each (P := fun r => ∀ b, ∀ q ∈ outLines, r.inStep b q ↔ r.w < 4 ∧ (q ∈ shipping → r.w = 0)) (by decide +kernel)
    (Host.kind_role t win) b _ line
  rw [made_step (List.mem_append_left _ (List.mem_append_right _ line))]
  simp only [who]
  have eight (low : kind t < 4) : (role t win).bodies ℓ = 8 := ite_eq_left low
  constructor
  · rintro ⟨i,hi,k,hk,e,yes⟩
    rw [eight yes.1] at hk
    refine ⟨8*i+k,by omega,?_,yes⟩
    rw [strips,show (8*i+k)/8 = i by omega,show (8*i+k)%8 = k by omega]; exact e
  · rintro ⟨V,lt,e,yes⟩
    exact ⟨V/8,by omega,V%8,by rw [eight yes.1]; exact Nat.mod_lt _ (by decide),e,yes⟩

theorem Stage.low_warp (h : Host ℓ) (low : kind t < 4) : t.2.val < 128 := by
  have := t.2.isLt; have := h.threads
  unfold kind at low; split_ifs at low <;> omega

namespace Stage
variable {V V' q q' : Nat}

/-- The uses of barrier 1 in a strip. -/
theorem visit_strip (lt : V < 8 * turns ℓ (pair t)) : visit true t (2*V) = strips V 819 ∧ visit true t (2*V+1) = strips V 834 := by
  unfold visit strips
  rw [ite_eq_left rfl,ite_eq_left (by omega : 2*V < 16 * turns ℓ (pair t)),ite_eq_left rfl,ite_eq_left (by omega : 2*V+1 < 16 * turns ℓ (pair t)),
    show 2*V/16 = V/8 by omega,show 2*V%16/2 = V%8 by omega,show (2*V+1)/16 = V/8 by omega,show (2*V+1)%16/2 = V%8 by omega,
    ite_eq_left (by omega : 2*V%2 = 0),ite_eq_right (by omega : ¬(2*V+1)%2 = 0)]
  exact ⟨rfl,rfl⟩

theorem strips_lt (h : V < V' ∨ V = V' ∧ q < q') : strips V q < strips V' q' := by
  rw [Spot.lt_def]; unfold strips; dsimp only; omega

theorem strips_inj (h : strips V q = strips V' q') : V = V' ∧ q = q' := by
  unfold strips at h; simp only [Spot.mk.injEq,true_and] at h; omega

end Stage

/-! ## An access and its place -/

namespace Cells
/-- The renaming of a unit's operation keeps its kind. -/
theorem op_copy {R S : Type} {f : R → S} {o : Op R .unit} {n : S} (h : o.mapR f = .copy n) : ∃ w, o = .copy w := by
  cases o <;> simp [Op.mapR] at h; exact ⟨_,rfl⟩
theorem op_read {R S : Type} {p : Perf} {f : R → S} {o : Op R p} {st : Strength Rd} {u : Use p} {x : Val} (h : o.mapR f = .read st u x) : o = .read st u x := by
  cases o <;> simp [Op.mapR] at h; obtain ⟨rfl,rfl,rfl⟩ := h; rfl
theorem op_write {R S : Type} {p : Perf} {f : R → S} {o : Op R p} {st : Strength Wr} {n : Nat} (h : o.mapR f = .write st n) : o = .write st n := by
  cases o <;> simp [Op.mapR] at h; obtain ⟨rfl,rfl⟩ := h; rfl
theorem access_signal {R S : Type} {f : R → S} {g : Nat → S} {y : Access Loc R .unit} {fp : List Loc} {up : Upd} {w : Val}
    (hf : y.fp = (Access.signal fp up w : Access Loc Nat .unit).fp) (ho : y.op.mapR f = (Access.signal fp up w : Access Loc Nat .unit).op.mapR g) :
    y = .signal fp up w := by
  obtain ⟨_,o⟩ := y
  cases hf
  cases o <;> simp [Access.signal,Op.mapR] at ho
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ho; rfl
end Cells

section
variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View ℓ runs G} {wins : Thread ℓ → Bool} {e : E} {l : Loc}

/-- **An access stands in the record of a place.** -/
theorem place_at (T : Tale v (fun t => (runs t).length) wins) (mem : G.IsMemOp e) (real : ¬G.IsInit e) (at_ : G.In e l) :
    ∃ t m p r, Did T t p m r ∧ (v.name e).record = some (t,m) ∧ Standing (ℓ.prog program) runs G v.name l e t m r := by
  obtain ⟨t,m,r,row,st⟩ := v.index.standing at_ mem real
  obtain ⟨_,hit⟩ := st.touch
  obtain ⟨p,D⟩ := did_hit T row hit
  exact ⟨t,m,p,r,D,by cases st with | own n | unit n => rw [n]; rfl,st⟩

/-- **What a record's unit accesses is an event**, issued by the record. -/
theorem Did.unit_at {T : Tale v (fun t => (runs t).length) wins} {m q j : Nat} {r : StepOut Loc} {b : Access Loc Nat .unit} (W : Whole T) (D : Did T t p m r)
    (here : (r.unit[q]?).bind (·[j]?) = some b) : ∃ e g y, v.name e = .unit t m q j ∧ v.name g = .own t m 0 q ∧ G.ev e = .unit g y ∧ y.fp = b.fp ∧
      y.op.mapR v.name = b.op.mapR (.unit t m q) := by
  obtain ⟨e,name⟩ := W.total (.unit t m q j) (by simp only [Prog.evAt,D.row,Option.bind_some,here]; rfl)
  obtain ⟨b',g,y,hb,ng,ev,eq⟩ := D.unit name
  obtain rfl := Option.some.inj (here.symm.trans hb)
  exact ⟨e,g,y,name,ng,ev,eq⟩
end

end Lachesis.Fp4
