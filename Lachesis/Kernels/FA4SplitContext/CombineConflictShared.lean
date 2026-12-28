import Kernels.FA4SplitContext.CombineWriteOrder
import Kernels.FA4SplitContext.CombineInitialized

/-! # All conflicting accesses to shared data are ordered -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t u : S.Thread} {p f a : Launched}
  {H : History c S p f a} {n x : Nat} {w d : H.E}

theorem writes_ordered (F : Frame H) (G : Supply H) (U : H.Units) (all : ∀ t, H.Present t)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (atW : H.X.In w (addr x n))
    (wd : H.X.Writes d) (nd : ¬H.X.IsInit d) (atD : H.X.In d (addr x n)) :
    w = d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  obtain ⟨t,ht,i,r,hr,W⟩ := writer H wr ni atW
  obtain ⟨b,A⟩ := W.active F G U ht hr
  have tx := W.block ht hr F G (expected H t b)
  subst x
  rcases le_or_gt 1152 n with big|upper
  · exact ring_pair F G U A (all t) big wr wd hr W nd atD
  obtain ⟨u,hu,ux,j,s,hs,D⟩ := at_byte F G (expected H t b) wd nd atD
  rcases le_or_gt 1024 n with lo|small
  · exact .inl (index_pair F G U A (all t) lo upper hr W hu ux hs D)
  rcases Nat.eq_zero_or_pos (H.barIndex t i) with old|late
  · rcases Nat.eq_zero_or_pos (H.barIndex u j) with old'|late'
    · exact .inl (old_pair F G U A (all t) small wr wd hr W old hu ux hs D old')
    have B := A.peer (u:=u) (hu.trans ht.symm) ux
    rw [←ux] at D atW
    exact (D.replaced F G U B (all u) hs small late' wr ni atW).imp_right Or.inl
  exact (W.replaced F G U A (all t) hr small late wd nd atD).imp Eq.symm Or.inr

theorem no_conflict (F : Frame H) (G : Supply H) (U : H.Units) (all : ∀ t, H.Present t)
    (hu : u.1.val = 2) (other : H.X.thOf d = some u)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (atW : H.X.In w (addr x n))
    (mem : H.X.IsMemOp d) (atD : H.X.In d (addr x n)) :
    w = d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  rcases mem with rd|wd
  · have sp : H.X.space (addr x n) ≠ .global := by
      simp only [addr,H.graph.space,Launches.prog,Option.bind_some,H.launches]
      intro h; cases h
    cases observe F G U hu (all u) other with
    | output _ _ ev => simp [Exec.Reads,acc?,ev,Op.reads] at rd
    | transfer _ live D which =>
      rcases which with rfl|rfl
      · obtain ⟨_,_,_,_,loc⟩ := D.heap G hu live atD
        exact (sp (global_of H loc)).elim
      simp [Exec.Reads,acc?,D.write,Op.reads] at rd
    | own ev role =>
      cases role with
      | localR => exact .inr ((safe F G U hu (all u) ev atD).order wr ni atW atD)
      | localW => simp [Exec.Reads,acc?,ev,Op.reads] at rd
      | input _ _ _ live =>
        obtain ⟨_,_,loc⟩ := CScan.word_byte H hu (input_size live) ev atD
        exact (sp (global_of H loc)).elim
      | arg =>
        rw [In,fp_own ev] at atD
        obtain ⟨_,hit,eq⟩ := List.mem_map.mp atD
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
        cases (Loc.byte.inj (congrArg Prod.snd eq)).2.1
      | empty fp _ _ => simp [In,fp_own ev,fp] at atD
      | warp _ fp | bar fp =>
        simp only [In,fp_own ev,fp,List.map_cons,List.map_nil,List.mem_singleton,addr,History.meet,History.bar] at atD
        cases congrArg Prod.snd atD
  have nd : ¬H.X.IsInit d := by rintro ⟨_,_,h⟩; simp [thOf,h] at other
  exact writes_ordered F G U all wr ni atW wd nd atD

end Lachesis.FA4SplitContext.Combine.Shared
