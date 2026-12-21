import Proofs.FA4.Allocator.Base
import Proofs.FA4.Matrix.Cover

/-! # A grant reaches every Tensor Memory access

Each role acquires barrier 2 before its first tile. An actual
after-fence in the role carries that acquisition to each issue.
-/

namespace Lachesis.FA4.Allocator

open Lachesis.Front Lachesis.FA4.Matrix
open Protocol (At Label)
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c j row col pc k : Nat} {i e a : E} {p q : Point}
  {b : Block ℓ c} {op : LaneOp} {x : Access Loc Empty .thread}

theorem Here.ne_touch (ha : Here f G u q k a x) (he : Touch f G t p i e) : a ≠ e := by
  rintro rfl
  obtain ⟨_,_,ha⟩ := ha
  obtain ⟨_,he,_⟩ := he.2
  rw [ha] at he
  cases he

/-- A thread's access reads no map: only a unit's read feeds an operand. -/
theorem Here.not_map (ha : Here f G u q k a x) : ∀ b ok, G.operand? a ≠ some (.map b ok) := by
  obtain ⟨_,_,h⟩ := ha
  obtain ⟨fp,op⟩ := x
  cases op with
  | read s u v => cases u <;> simp [Exec.operand?, Exec.acc?, h, Op.mapR, Op.operand?]
  | _ => simp [Exec.operand?, Exec.acc?, h, Op.mapR, Op.operand?]

/-- A touch of a cell reads no map: an MMA's operand or a lane's Tensor Memory access. -/
theorem Touch.not_map (he : Touch f G t p i e) : ∀ b ok, G.operand? e ≠ some (.map b ok) := by
  obtain ⟨a,he,h⟩ := he.2
  rcases h with ⟨-, -, ⟨_,op,_,hop,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨-,-,_, -, h⟩
  · intro b ok ho
    simp [Exec.operand?, Exec.acc?, he, Op.operand?] at ho
    subst ho
    simp only [reads, inputFP] at hop
    split_ifs at hop <;> simp at hop
  · simp [Exec.operand?, Exec.acc?, he, Op.operand?]
  · split at h <;> obtain ⟨_,rfl⟩ := h <;> simp [Exec.operand?, Exec.acc?, he, Op.operand?]

private def Begins (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Nat) (i : E) : Prop :=
  ∃ u : Thread ℓ, Lead c u ∧ f.reached u ⟨0,0,556⟩ ∧
    ∀ {a b v}, Here f G u ⟨0,0,556⟩ 3 a ⟨rectangle c 0 128 512,.rmw .weak (.alloc b 16) none v⟩ →
      ∃ s, Relation.ReflGen G.CarriedBy a s ∧ G.BasePath s i

namespace Context

variable (H : Context d f G) (M : Execution d f G)
include H M

private theorem enter (hc : t.1.val = c)
    (hl : Label f t ⟨0,0,pc⟩ (.bar 2 416 true 0 t.2.val))
    (hi : At f G t p 0 i) (ht : G.tcgen05 i = true) (hf : f.Prior d t q) (hm : marker q.pc = some .after)
    (hp : 0 < q.outer) (hq : q < p) : Begins f G c i := by
  obtain ⟨u,hu⟩ := H.leader hc
  have hlt : (⟨0,0,pc⟩ : Point) < q := .inl hp
  obtain ⟨h0,x,hx,hx',hb⟩ := H.start hu hc hl hi.reached (Point.trans hlt hq)
  obtain ⟨v,_,hv,hf⟩ := M.fence (.inl ⟨rfl,rfl⟩) (prior_reached hf hi.reached hq) hm
  refine ⟨u,hu,h0,fun he => ?_⟩
  obtain ⟨s,hs,hp⟩ := hb he
  exact ⟨s,hs,hp.trans (Exec.path_after hf (hx.po H.events.upTo hv hlt) (hv.po H.events.upTo hi hq) ht)⟩

private theorem matrix_start {o : Bool} (ht : Engine f c t)
    (hi : At f G t (b.mul o j) 0 i) (hti : G.tcgen05 i = true) : Begins f G c i := by
  let q := Point.mk (b.tile+1) 0 665
  have hf : f.Prior d t q := M.matrix.mandatory
    ⟨Nat.succ_pos _,by rw [ht.cta]; exact b.ht,rfl,by
      simp [q,Site.stage,ht.warp]⟩
  apply H.enter M ht.cta (grant_label f ht.warp) hi hti hf rfl (Nat.succ_pos _)
  refine Or.inr ⟨rfl,?_⟩
  simp only [q,Block.mul,Part.site,Part.pc,Part.code]
  cases o <;> simp; split_ifs <;> omega

private theorem transfer_start (h : Move f G t i e b j op row col) : Begins f G c i := by
  by_cases ho : op.output = false
  · have ht := h.soft ho
    have ht' : t.2.val < 256 := by have := ht.group; have := b.hg; omega
    have hl : Label f t ⟨0,0,1114⟩ (.bar 2 416 true 0 t.2.val) := by simp [Label,siteAt,Site.entry,ht']
    obtain ⟨hf,hm⟩ := ht.mark (m := .after) M.matrix 1177 2532 (by decide) (by decide) rfl rfl
    apply H.enter M h.cta hl h.point h.tcgen05 hf hm (Nat.succ_pos _)
    cases op <;> simp [LaneOp.output] at ho <;>
      refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩ <;>
      simp only [Block.atKey,Block.lane,Lane.site,Lane.pc] <;> split_ifs <;> omega
  have ht := h.correction (by simp_all)
  have hl : Label f t ⟨0,0,3461⟩ (.bar 2 416 true 0 t.2.val) := by simp [Label,siteAt,Site.entry,ht.group]
  by_cases hd : op = .drain
  · subst op
    obtain ⟨hf,hm⟩ := ht.mark (m := .after) M.matrix b 4041 (by decide) rfl rfl
    apply H.enter M h.cta hl h.point h.tcgen05 hf hm (Nat.succ_pos _)
    have hz : b.z+1 = keys ℓ := h.valid.2.2.2.2
    refine Or.inr ⟨rfl,Or.inr ⟨hz.symm,?_⟩⟩
    simp only [Block.tail,Block.lane,Lane.site,Lane.pc]
    omega
  have hop : op = .rescaleLd ∨ op = .rescaleSt := by cases op <;> simp_all [LaneOp.output]
  obtain ⟨hf,hm⟩ := h.mark (m := .after) M.matrix hop 3571 (.inl rfl) rfl rfl
  apply H.enter M h.cta hl h.point h.tcgen05 hf hm (Nat.succ_pos _)
  rcases hop with rfl | rfl <;> refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩ <;>
    simp only [Block.afterKey,Block.lane,Lane.site,Lane.pc] <;> (try split_ifs) <;> omega

theorem granted (he : Touch f G t p i e) (hl : G.In e (.cell c row col)) :
    ∃ u : Thread ℓ, Lead c u ∧ f.reached u ⟨0,0,556⟩ ∧
      ∀ {a b v}, Here f G u ⟨0,0,556⟩ 3 a ⟨rectangle c 0 128 512,.rmw .weak (.alloc b 16) none v⟩ →
        G.Cause a e := by
  obtain ⟨hr,hc,b,_,h⟩ := he.cell hl
  have hb : Begins f G c i := by
    rcases h with ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,_,h⟩
    · exact H.matrix_start M h.engine h.point (h.issue.elim fun _ hi => Exec.tcgen05_of_asyncOp hi.2)
    · exact H.matrix_start M h.engine h.point (Exec.tcgen05_of_asyncOp h.issue.2)
    · exact H.transfer_start M h
  obtain ⟨u,hu,hp,hx⟩ := hb
  refine ⟨u,hu,hp,?_⟩
  intro a b v ha
  obtain ⟨s,hs,hp⟩ := hx ha
  have hb : G.BaseCause a e := ⟨s,i,hs,.single (.inl he.edge),.single hp⟩
  exact hb.on_cell (by simp [Exec.In,ha.fp,cell_rectangle,hr,hc]) hl ((M.handoffs c).space_cell ..) (ha.ne_touch he)
    ha.not_map (Touch.not_map he)

end Context
end Lachesis.FA4.Allocator
