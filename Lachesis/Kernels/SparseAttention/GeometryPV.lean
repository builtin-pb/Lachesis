import Kernels.SparseAttention.GeometryChain
import Kernels.SparseAttention.GeometryContinue
import Kernels.SparseAttention.GeometryShared

/-! # The four products for one half of the 512 output features

The first product in a later tile may receive a mix of rescaled and
untouched cells. The following products read their immediate predecessors. -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {s u i h e r tile : Nat}
    {steps : Nat → Issue E} {start : Bool} {seed : Nat → Nat → Nat} {q : Nat → Nat → Nat → Nat}

def Issue.acc (p : Issue E) (s u i : Nat) (start : Bool) (h z : Nat) :=
  bits (written (pv s u i (start || i != 0)) (Numerics.dot wsKey Numerics.blackwell)
    (p.args (start || i != 0)) p.item.pick) (32*(256*h+z)) 32

def ValInput (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E) (c s u i : Nat)
    (W : Nat → Nat → Nat) : Prop :=
  ∀ z < 256, ∀ l < 16,
    W (16*i+l) (256*u+z) < 2^16 ∧ ∀ y < 2,
      ByteOf X rd (sm c (kv s (16*i+l) (256*u+z) y)) (W (16*i+l) (256*u+z)) y

def Seed (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E) (c u : Nat)
    (seed : Nat → Nat → Nat) : Prop :=
  ∀ h < 64, ∀ z < 256,
    let l := Loc.cell c (h+64*(z/128)) (128*u+z%128)
    Supplied X rd l (dst c (128*u) 256) (256*h+z) (seed h (256*u+z)) ∨
      Supplied X rd l [l] 0 (seed h (256*u+z))

set_option maxHeartbeats 800000
set_option pp.maxSteps 180

theorem value_chain (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (issued : ∀ i < 4, Issued X t (pv s u i (start || i != 0)) (Numerics.dot wsKey Numerics.blackwell)
      (probs t.1 i) (vals t.1 s u i) (dst t.1 (128*u) 256) (steps i))
    (seq : ∀ i < 4, i ≠ 0 → (steps (i-1)).n < (steps i).n ∧
      Between X ((steps (i-1)).write (start || i-1 != 0)) ((steps i).event 2))
    (P : ∀ i < 4, ∀ h < 64, ∀ z < 16,
      Published X ((steps i).event 0) t.1 h (16*i+z) (q ((16*i+z)/32) h))
    (V : ∀ i < 4, ValInput X ((steps i).event 1) t.1 s u i (operand k d false r tile))
    (first : start = true → Seed X ((steps 0).event 2) t.1 u seed)
    (hh : h < 64) (he : e < 512) (hu : e/256 = u) (zero : start = false → seed h e = 0) :
    Chain 4 (fun l => Soft.rounded (q (l/32) h) (l%32))
      (fun l => operand k d false r tile l e) (seed h e) ((steps 3).acc s u 3 start h (e%256)) := by
  subst u
  have space : X.space = d.V.spaceOf := by rw [exe.space]; rfl
  refine pv_chain (s := s) (e := e) (h := h)
    (z := fun i => (steps i).acc s (e/256) i start h (e%256)) hh he zero ?_
  intro i hi
  have prod := issued i hi
  obtain ⟨A,ha',hp⟩ := probabilities (q := q) ha space prod.a (P i hi)
  obtain ⟨B,hb',hv⟩ := shared16
    (W := fun z l => operand k d false r tile (16*i+l) (256*(e/256)+z))
    ha.wf space prod.b (V i hi)
  have prev : ∃ C, (start || i != 0) = true →
      ((steps i).args (start || i != 0))[2]? = some (.num C) ∧
      bits C (32*(256*h+e%256)) 32 = if i = 0 then seed h e else
        (steps (i-1)).acc s (e/256) (i-1) start h (e%256) := by
    by_cases yes : (start || i != 0) = true
    · by_cases h0 : i = 0
      · subst i
        have hs : start = true := by simpa using yes
        obtain ⟨C,hc,eq⟩ := accumulator (old := fun h z => seed h (256*(e/256)+z))
          ha space (prod.c yes) (first hs)
        refine ⟨C,fun _ => ⟨by rw [Issue.argC _ yes,hc],?_⟩⟩
        simpa only [Nat.div_add_mod,ite_true] using eq h hh (e%256) (by omega)
      · have prior := issued (i-1) (by omega)
        obtain ⟨C,hc,eq⟩ := continued exe ha (seq i hi h0).1 (addr := 128*(e/256)) (cols := 256)
          prior.head prod.head prior.result (prod.c yes) (seq i hi h0).2
        exact ⟨C,fun _ => ⟨by rw [Issue.argC _ yes,hc],by rw [ite_eq_right h0]; exact eq h hh _ (by omega)⟩⟩
    · exact ⟨0,fun h => (yes h).elim⟩
  obtain ⟨C,hc⟩ := prev
  refine ⟨(steps i).args (start || i != 0),(steps i).item.pick,A,B,C,by rw [Issue.argA,ha'],
    by rw [Issue.argB,hb'],hc,hp h hh,?_,rfl⟩
  intro z hz
  simpa only [Nat.div_add_mod] using hv (e%256) (by omega) z hz

end Lachesis.SparseAttention.Layout
#print axioms Lachesis.SparseAttention.Layout.value_chain
