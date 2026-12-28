import Kernels.SpeculativeTree.ChunkFetchPlan
import Kernels.SpeculativeTree.ChunkFetchSource
import Kernels.SpeculativeTree.FineOrder

/-! # Concurrent accesses to a final shared cell

A read of a warp sum and the subsequent update by the first warp
belong to the same lane. Independent writes within one phase are either
equal broadcasts of an ordinary word or two atomic minima. -/
namespace Lachesis.SpeculativeTree.Fine
open Front Exec
open CoarseStage (crossing)
variable {S : Launches} {x : Batch} {t u : S.Thread} {d : Cell}
  {s p i j v z y y' b : Nat} {op : Op Empty .thread} {fp : List Location}

private theorem adjacent {a : Cell}
    (h : Put x t.2.1.val y s d v) (w : Put x u.2.1.val y' (s+1) a z)
    (eq : d = a) : s = 4 := by
  cases h <;> cases w <;> grind

private theorem same_lane {a : Cell}
    (hf : Fetch x t y 5 fp v) (hw : a.Valid) (eq : fp = a.fp t)
    (cell : a = .word (4*u.2.2.val)) : u.2.2.val = t.2.2.val := by
  cases hf with
  | warp _ bound =>
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (Cell.nonempty t a)
    have val : (Cell.word (4*t.2.2.val)).Valid := by simp [Cell.Valid]; omega
    have other : l ∈ (Cell.word (4*t.2.2.val)).fp t := by rw [← eq] at hl; exact hl
    have agree := Cell.unique val hw other hl
    rw [cell,Cell.word.injEq] at agree
    omega

structure Need (x : Batch) (t : S.Thread) (y p : Nat) (d : Cell) : Prop where
  source : ∃ s < p, ∃ v, Put x t.2.1.val y s d v
  sync : ∀ {u : S.Thread} {op y'}, u.2.1.val = t.2.1.val → Out x u y' p d op → u.2.2.val = t.2.2.val

private theorem init_only (h : Put x b y p d v) (eq : d = .word 2048) : p = 1 := by
  cases h <;> simp at eq ⊢ <;> omega

theorem Need.index (lt : 1 < p) (hc : ∀ c, crossing x t.2.1.val = some c → 8 < p) :
    Need x t y p (.word 2048) := by
  refine ⟨⟨1,lt,_,.init⟩,?_⟩
  intro u op y' hb out
  cases out with
  | plain h _ => have := init_only h rfl; omega
  | minimum cross => obtain ⟨c,h⟩ := cross; rw [hb] at h; have := hc c h; omega

theorem Need.valid (h : Need x t y p d) : d.Valid := by
  obtain ⟨_,_,_,src⟩ := h.source
  exact src.valid

private theorem delayed (h : Put x b y p d v)
    (delay : p = 3 ∨ p = 12) (he : d = .word 2052) : False := by
  cases h <;> grind

theorem Fetch.need (hf : Fetch x t y p fp v) (bound : t.2.2.val < 1024) :
    ∃ d, fp = Cell.fp t d ∧ Need x t y p d := by
  obtain ⟨s,d,rfl,fresh⟩ := hf.plan bound
  refine ⟨d,rfl,⟨s,fresh.earlier,v,fresh.put⟩,?_⟩
  intro u op y' hb out
  cases out with
  | minimum => exact (fresh.plain rfl).elim
  | plain put own =>
    rcases fresh.delay with rfl|⟨hd,late⟩
    · obtain rfl := adjacent fresh.put put rfl
      exact same_lane hf fresh.put.valid rfl (own rfl)
    exact (delayed put late hd).elim

variable {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}
    {P : Plans H} {e a : H.E} {k m : Nat} {op' : Op Empty .thread}

theorem Out.not_tc (h : Out x t y p d op)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨d.fp t,op⟩)) : H.X.tcgen05 e = false := by
  cases h <;> rw [tcgen05,ev]

theorem Out.reads (h : Out x t y p d op) (rd : op.reads) :
    ∃ s < p, ∃ v, Put x t.2.1.val y s d v := by
  cases h with
  | plain => contradiction
  | minimum => exact ⟨1,by decide,_,.init⟩

theorem synced (ev : H.X.ev e = .own t (t,i) k (.acc ⟨d.fp t,op⟩))
    (ha : H.X.ev a = .own t (t,j) m (.acc ⟨d.fp t,op'⟩)) :
    H.X.proxy e = .generic → H.X.proxy a = .generic → H.X.AtomicWith e a := fun pe pa =>
  .inl ⟨.inl ⟨_,_,_,_,_,_,_,ev,ha⟩,pe.trans pa.symm,
    fun _ _ => ⟨by simp [SameFp,In,Cell.mapped ev,Cell.mapped ha],.inl (by rw [Exec.address,Exec.address,ev,ha];rfl)⟩⟩

end Lachesis.SpeculativeTree.Fine
