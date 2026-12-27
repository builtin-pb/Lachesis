import Kernels.SparseAttention.GeometryChain
import Kernels.SparseAttention.GeometryContinue
import Kernels.SparseAttention.GeometryQuery

/-! # From the 18 issued QK products to the score at a head and slot -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {s i b h j r tile qs : Nat}
    {steps copies : Nat → Issue E}

/-- One of the two blocks of the partial scores in a packed write. -/
def Issue.score (p : Issue E) (s i b h j : Nat) :=
  bits (written (qk s i) (Numerics.dot wsKey Numerics.blackwell) (p.args (i != 0)) p.item.pick)
    (32*(128*h+(j+64*b))) 32

def KeyInput (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E) (c s i : Nat)
    (W : Nat → Nat → Nat) : Prop :=
  ∀ r < 128, ∀ z < 16,
    let e := feature (r/64) (16*i+z)
    W (r%64) e < 2^16 ∧ ∀ y < 2, ByteOf X rd (sm c (kv s (r%64) e y)) (W (r%64) e) y

/-- Unwritten query heads may contribute arbitrary bits to the same
packed load. Constrain only the head whose score is being proved. -/
def QueryInput (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E) (c s i h : Nat)
    (W : Nat → Nat) : Prop :=
  ∀ r < 128, ∀ z < 16,
    let e := feature (r/64) (16*i+z)
    ∃ x < 2^16, (r%64 = h → x = W e) ∧ ∀ y < 2, ByteOf X rd (sm c (kv s (r%64) e y)) x y

set_option maxHeartbeats 800000
set_option pp.maxSteps 180

theorem score_chain (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (issued : ∀ i < 18, Issued X t (qk s i) (Numerics.dot wsKey Numerics.blackwell)
      (rectangle t.1 (qCol i) 128 8) (keys t.1 s i) (dst t.1 400 128) (steps i))
    (copy : ∀ i < 18, Copied X t qs i (copies i))
    (seq : ∀ i < 18, i ≠ 0 → (steps (i-1)).n < (steps i).n ∧
      Between X ((steps (i-1)).write (i-1 != 0)) ((steps i).event 2))
    (own : ∀ i < 18, (copies i).n < (steps i).n ∧
      Between X ((copies i).event 1) ((steps i).event 0))
    (Q : ∀ i < 18, QueryInput X ((copies i).event 0) t.1 qs i h (query k d r h))
    (K : ∀ i < 18, KeyInput X ((steps i).event 1) t.1 s i (operand k d false r tile))
    (hh : h < 64) (hj : j < 64) (hb : b < 2) :
    Chain 18 (query k d r h ∘ feature b) (operand k d false r tile j ∘ feature b) 0
      ((steps 17).score s 17 b h j) := by
  refine qk_chain (s := s) (z := fun i => (steps i).score s i b h j) hh hj hb ?_
  intro i hi
  have prod := issued i hi
  have query := Q i hi
  unfold QueryInput at query
  dsimp only at query
  choose! W small known bytes using query
  obtain ⟨A,ha',hq⟩ := (copy i hi).input (W := W)
    prod exe ha (own i hi).1 (fun l hl z hz => ⟨small l hl z hz,bytes l hl z hz⟩) (own i hi).2
  obtain ⟨B,hb',hk⟩ := shared16
    (W := fun l z => operand k d false r tile (l%64) (feature (l/64) (16*i+z)))
    (d := d) ha.wf (by rw [exe.space]; rfl) prod.b (K i hi)
  have prev : ∃ C, i ≠ 0 → ((steps i).args (i != 0))[2]? = some (.num C) ∧
      bits C (32*(128*h+(j+64*b))) 32 = (steps (i-1)).score s (i-1) b h j := by
    by_cases h0 : i = 0
    · exact ⟨0,fun hn => (hn h0).elim⟩
    have yes : (i != 0) = true := by simp [h0]
    have prior := issued (i-1) (by omega)
    obtain ⟨C,hc,eq⟩ := continued exe ha (seq i hi h0).1 (addr := 400) (cols := 128)
      prior.head prod.head prior.result (prod.c yes) (seq i hi h0).2
    exact ⟨C,fun _ => ⟨by rw [Issue.argC _ yes,hc],eq h hh _ (by omega)⟩⟩
  obtain ⟨C,hc⟩ := prev
  refine ⟨(steps i).args (i != 0),(steps i).item.pick,A,B,C,by rw [Issue.argA,ha'],
    by rw [Issue.argB,hb'],hc,?_,?_,rfl⟩
  · intro z hz
    rw [hq _ (by omega) z hz,known (h+64*b) (by omega) z hz (by omega),
      show (h+64*b)/64 = b by omega]
  · intro z hz
    simpa only [show (j+64*b)%64 = j by omega,show (j+64*b)/64 = b by omega]
      using hk (j+64*b) (by omega) z hz

end Lachesis.SparseAttention.Layout
#print axioms Lachesis.SparseAttention.Layout.score_chain
