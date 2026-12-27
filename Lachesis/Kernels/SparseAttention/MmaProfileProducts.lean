import Kernels.SparseAttention.MmaProfileSeed
import Kernels.SparseAttention.SoftLink

/-! # Connecting the recorded products to the lane transcripts

Only the selected 32 query heads need defined bytes. Both halves
participate in every packed probability and accumulator read. -/

namespace Lachesis.SparseAttention.Mma
open Front Layout

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {r p I j b h e u z g : Nat}
    {w : Profile t (runs t) r p I} {M : Events X w} {F : Soft.Family k runs t.1 r I}

structure Inputs (M : Events X w) (d : KDecoded) (g : Nat) : Prop where
  query : ∀ i < 18, ∀ h < 32, QueryInput X ((M.copies i).event 0) t.1 ((I+1)%3) i (32*g+h)
    (SparseAttention.query k d r (32*g+h))
  keys : ∀ j < tiles k r, ∀ i < 18, KeyInput X ((M.scores j i).event 1) t.1 ((I+j)%3) i
    (operand k d false r j)
  values : ∀ j < tiles k r, ∀ u < 2, ∀ i < 4, ValInput X ((M.values j u i).event 1)
    t.1 ((I+j)%3) u i (operand k d false r j)

namespace Paired

theorem probability (ord : Paired M F) (exe : (k.prog d).Executes runs X)
    (hj : j < tiles k r) (hu : u < 2) (hh : h < 64) {i : Nat} (hi : i < 4) (hz : z < 16) :
    Published X ((M.values j u i).event 0) t.1 h (16*i+z)
      (((F.lane ((16*i+z)/32) h).stage j).tile.q) := by
  let l := 16*i+z
  have hl : l < 64 := by unfold l; omega
  have hb : l/32 < 2 := by omega
  have step := (F.valid _ hb _ hh).steps _ hj
  have order := ord.publish _ hj _ hu _ hh l hl
  rw [show l/16 = i by unfold l; omega] at order
  have pub := step.handoff.pair (l := l) exe step.send
    (by rw [F.warp hb hh]; omega) (rd := (M.values j u i).event 0)
    (fun wr ev => order wr _ _ ev)
  rw [F.block _ hb _ hh,F.index _ hb _ hh,show (64*(l/32)+h)%64 = h by omega] at pub
  exact pub

set_option maxHeartbeats 1200000
set_option pp.maxSteps 220

theorem products (ord : Paired M F) (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hg : g < 2) (src : Inputs M d g) (S : Scaled F) :
    Soft.Products k d r g (F.part g) (F.last g)
      (fun j h => M.acc j (32*g+h)) (fun j h => M.seed S j (32*g+h))
      (fun h => Output.result F.vectors (32*g+h)) := by
  constructor
  · intro j hj b hb h hh l hl
    have head : 32*g+h < 64 := by omega
    have got := ord.score_read exe ha hj hb head l hl
    dsimp only [Soft.Family.part]
    rw [got]
    exact score_chain exe ha (M.qk j hj) M.cp
      (fun i hi nz => ⟨M.scoreOrder hj hi nz,ord.qk _ hj _ hi nz⟩)
      (fun i hi => ⟨M.beforeScore hj hi,ord.cp _ hj _ hi⟩)
      (fun i hi => src.query i hi h hh) (src.keys j hj) head hl hb
  · intros; rfl
  · intro j hj nz h hh e he no
    dsimp only [Events.seed]
    rw [ite_eq_right (Nat.ne_of_gt nz),ite_eq_right (by simpa only [Soft.Family.part] using
      (Bool.eq_false_iff.mp no))]
  · intro j hj nz b hb h hh yes u hu
    have head : 32*g+h < 64 := by omega
    have st := S.strip j hj nz b hb _ head yes u hu
    exact ⟨_,_,st.multiply,fun e he own place => ord.scaled_input S exe ha hj nz hb head yes hu he own place⟩
  · intro j hj h hh e he
    have hu : e/256 < 2 := by omega
    have head : 32*g+h < 64 := by omega
    refine value_chain (u := e/256) (e := e) (start := j != 0)
      (q := fun b h => ((F.lane b h).stage j).tile.q) (seed := M.seed S j)
      exe ha (M.pv j hj _ hu)
      (fun i hi nz => ⟨M.valueOrder hj hu hi nz,ord.pv _ hj _ hu _ hi nz⟩)
      (fun i hi h hh z hz => ord.probability exe hj hu hh hi hz) (src.values _ hj _ hu)
      (fun nz => ord.seed S exe hj hu (by simp at nz; omega)) head he rfl ?_
    intro first
    simp only [bne_eq_false_iff_eq] at first
    subst j
    rfl
  · intro b hb h hh
    exact ord.output_read exe ha hb (by omega : 32*g+h < 64)

end Paired
end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.Paired.products
