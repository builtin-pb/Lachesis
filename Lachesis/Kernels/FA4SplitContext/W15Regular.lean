import Kernels.FA4SplitContext.W15Validity
import Kernels.FA4SplitContext.W15Group
import Kernels.FA4SplitContext.PrepareSound
import Kernels.FA4SplitContext.PrepareAcross

/-! # Safety obligations for scheduler-warp events

The only update with a possible final-state obligation is setmaxnreg.
The mailbox synchronization and data bytes are disjoint.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Location} {y : Ev Location}
  {i k o n : Nat} {v : Val}

def Here (H : History c S p f a) (w : H.E) (l : Location) :=
  (∃ x, l ∈ Tile.shared x 2368 32) ∧ H.X.originCta w = H.X.home l

theorem Here.space (h : Here H w l) : H.X.space l = .shared := by
  obtain ⟨⟨_,hl⟩,_⟩ := h
  obtain ⟨_,_,rfl⟩ := shared_byte hl
  simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem here (ht : t.1.val=1) (ev : H.X.ev w = .own t (t,i) k y)
    (fp : H.X.fp w = Tile.shared t.2.1.val o n)
    (lo : 2368 ≤ o) (hi : o+n ≤ 2400) (hit : H.X.In w l) : Here H w l := by
  rw [In,fp] at hit
  obtain ⟨j,hj,rfl⟩ := shared_byte hit

  refine ⟨⟨t.2.1.val,List.mem_map.mpr ⟨o+j-2368,List.mem_range.mpr (by omega),?_⟩⟩,?_⟩
  · simp only [show 2368+(o+j-2368)=o+j by omega]
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  simp only [originCta,ctaOf,thOf,ev,Option.map_some,Option.getD_some,H.cta_location,ht,home]
  rfl

structure Proper (H : History c S p f a) (w : H.E) : Prop where
  defined : ∀ op ∈ H.X.acc? w, op.2.defined = true
  phase : H.X.mbUpdate w → (H.X.rv w).phase = 0
  free : S.prog.Complete H.runs → H.X.Writes w → (∀ w', ¬ H.X.co w w') → (H.X.wv w).owed = false
  area : ∀ l, H.X.In w l → H.X.space l = .global ∨ H.X.space l = .param ∨
      Here H w l ∨ H.X.space l = .res
  writes : H.X.Writes w → ∀ l, H.X.In w l →
      ((∃ n, H.X.wv w = .num n) ∧ (H.X.space l = .global ∨ ∃ x, l ∈ Tile.shared x 2384 16)) ∨
      (H.X.Reads w ∧ (H.X.space l = .res ∨ ∃ x, l ∈ Tile.shared x 2368 16))

namespace Proper


theorem lift (ht : t.1.val=1) (who : H.X.thOf w = some t)
    (ok : Prepare.Proper H w) : Proper H w := by
  have dis (l) (h : H.X.In w l) : l ∉ Prepare.scratch := by
    intro hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    have := H.address_tag who h
    simp [ht] at this
  refine ⟨ok.defined,fun h => (ok.phase h).elim,fun _ h _ => ok.free h,?_,?_⟩
  · exact fun l h => (ok.area l h).imp_right
      (Or.imp_right (Or.imp_left (fun hl => (dis l h hl).elim)))
  intro wr l h
  rcases ok.writes wr l h with ⟨val,hl⟩|⟨read,sp⟩
  · exact .inl ⟨val,.inl (hl.resolve_right (dis l h))⟩
  exact .inr ⟨read,.inl sp⟩

theorem empty (ev : H.X.ev w = .own t (t,i) k y)
    (nil : y.fp = []) (none : ∀ a, y ≠ .acc a) : Proper H w := by
  have no : ¬H.X.Writes w := by
    cases y with
    | acc => exact (none _ rfl).elim
    | _ => simp [Writes,acc?,ev]
  refine ⟨?_,?_,fun _ h => (no h).elim,?_,fun h => (no h).elim⟩
  · cases y with
    | acc => exact (none _ rfl).elim
    | _ => simp [acc?,ev]

  · cases y with
    | acc => exact (none _ rfl).elim
    | _ => simp [mbUpdate,upd?,acc?,ev]
  intro l h
  simp [In,fp_own ev,nil] at h

theorem nonlocal (h : Proper H w) (hit : H.X.In w l) : H.X.space l ≠ .local := by
  rcases h.area _ hit with sp|sp|hl|sp
  · rw [sp]; simp
  · rw [sp]; simp
  · rw [hl.space]; simp
  · rw [sp]; simp

theorem lifetime (h : Proper H w) (l : Location) : ¬H.X.Remote w l := by
  rintro ⟨_,hit,place,remote⟩
  rcases h.area _ hit with sp|sp|hl|sp
  · simp [sp] at place
  · simp [sp] at place
  · exact remote hl.2
  simp [sp] at place

theorem blind (h : Proper H w) (write : H.X.Writes w) (no : ¬ H.X.Reads w)
    (hit : H.X.In w l) : H.X.space l = .global ∨ ∃ x, l ∈ Tile.shared x 2384 16 :=
  ((h.writes write _ hit).resolve_right (fun h => no h.1)).2

theorem object (h : Proper H w) (write : H.X.Writes w) (obj : (H.X.wv w).obj)
    (hit : H.X.In w l) : H.X.space l = .res ∨ ∃ x, l ∈ Tile.shared x 2368 16 := by
  rcases h.writes write _ hit with ⟨⟨_,num⟩,_⟩|read
  · rw [num] at obj; contradiction
  exact read.2


end Proper
end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Proper.lift
