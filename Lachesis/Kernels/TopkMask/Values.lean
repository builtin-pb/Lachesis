import Kernels.TopkMask.Shape
import Kernels.TopkMask.RangeRead
import Kernels.TopkMask.RangeAllowed
import Proofs.Kit.Solo

/-! # Data words

Every data read returns a number if none of its sources is an
object. A fetch-add on such a number produces a number. This direction
matters because an undefined read-modify-write could retain its input. -/

namespace Lachesis.TopkMask
open Front Exec

variable {S : Launches} {H : History S} {t : S.Thread} {e : H.E}
  {i k : Nat} {ls : List (Option Nat × Loc)} {op : Op Empty .thread}
  {l : Option Nat × Loc}

theorem Scalar.access (h : Scalar op)
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨ls,op⟩)) : ¬H.X.mbUpdate e ∧
    ((H.X.Reads e → ∃ n, H.X.rv e = .num n) →
      (∀ a ∈ H.X.acc? e, a.2.defined = true) ∧ (∃ n, H.X.wv e = .num n)) := by
  constructor
  · cases h <;> simp [mbUpdate,upd?,acc?,he,Op.mapR]
  intro hr
  cases h with
  | store s n =>
    exact ⟨by simp [acc?,he,Op.mapR,Op.defined],n,by simp [wv,acc?,he]⟩
  | load v | add _ _ v | test _ v | wait _ v =>
    obtain ⟨m,hn⟩ := hr (by simp [Reads,acc?,he,Op.mapR,Op.reads])
    simp only [rv,acc?,he] at hn
    change v = .num m at hn
    subst v
    constructor
    · intro a ha
      simp [acc?,he] at ha
      subst a
      rfl
    · exact ⟨_,by rw [wv]; simp only [acc?,he,Op.mapR,Upd.eval,Option.getD_some]; rfl⟩

namespace History

structure Byte (H : History S) (t : S.Thread) (l : Option Nat × Loc) : Prop where
  init : (S.prog.init l).obj = false
  space : H.X.space l = .global ∨ H.X.space l = .param ∨
    H.X.space l = .shared ∧ H.X.home l = (t.1.val,t.2.1.val)

theorem Byte.data (h : H.Byte t l) : H.X.space l ≠ .res := by
  rcases h.space with eq|eq|⟨eq,_⟩ <;> simp [eq]

private theorem init_byte (κ : Fin S.launches.length) (name : String)
    (loc : Option (Nat × Option Nat)) (o : Nat) :
    (S.prog.init (some κ.val,.byte name loc o)).obj = false := by
  change (S.launches[κ.val]?.elim .leftover fun g => g.ℓ.init g.d (.byte name loc o)).obj = false
  rw [List.getElem?_eq_getElem κ.isLt,Option.elim_some]
  exact KLaunch.init_byte_obj _ _ (p := loc) rfl

private theorem shared_byte (H : History S) (t : S.Thread) (name : String) (o : Nat) :
    H.Byte t (some t.1.val,.byte name (some (t.2.1.val,none)) o) := by
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  exact ⟨init_byte t.1 name _ _,.inr (.inr ⟨H.shared_space t.1 _ _ _,by rw [home]; rfl⟩)⟩

theorem byte_of (H : History S) {e : H.E} (he : H.X.ev e = .own t (t,i) k (.acc ⟨ls,op⟩))
    (h : Window t ls) (hl : H.X.In e l) : H.Byte t l := by
  rw [In,fp_own he] at hl
  cases h with
  | heap a o =>
    simp only [Ev.fp,List.map_map] at hl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨_,c⟩ := H.call t.1
    simp only [Function.comp_apply,c.byte]
    refine ⟨?_,.inl (by rw [H.graph.space]; rfl)⟩
    unfold Launches.prog
    dsimp only
    split <;> rfl
  | shared o =>
    simp only [Ev.fp,Lane.sharedWord,List.map_map] at hl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    exact H.shared_byte t smem (o+b)
  | flag =>
    simp only [Ev.fp,Reset.flag,List.map_map] at hl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    exact H.shared_byte t flagName b
  | @param p j hp =>
    simp only [Ev.fp,List.map_map] at hl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    exact ⟨init_byte t.1 p.name none b,.inr (.inl (H.param_space hp t.1 b))⟩

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Scalar.access
#print axioms Lachesis.TopkMask.History.byte_of
