import Kernels.FA4SplitContext.FMailGraph
import Kernels.FA4SplitContext.FBarriers
import Kernels.FA4SplitContext.InitUse
import Kernels.FA4SplitContext.W15Validity

/-! # Establishing the scheduler's initial mailbox assumptions at any cut -/
namespace Lachesis.FA4SplitContext.Tile
open Front Exec W15
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {e : H.E} {x y j : Nat} {empty b : Bool} {l : Location}

private theorem same {x' : Nat} (hj : j < 8)
    (mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (offset empty+j)) ∈
      shared x' (offset b) 8) : x' = x ∧ b = empty := by
  obtain ⟨i,hi,eq⟩ := shared_byte mem
  simp at eq
  refine ⟨eq.1.symm,?_⟩
  cases b <;> cases empty <;> simp [offset] at eq ⊢ <;> omega

private theorem word_event (F : Frame H)
    (mem : l ∈ shared x (offset empty) 8)
    (use : H.X.Writes e ∨ ∀ b, H.X.In e b ↔ b ∈ shared x (offset empty) 8)
    (ni : ¬H.X.IsInit e) (hit : H.X.In e l) :
    Fresh H x empty e ∨ Publication H x empty e ∨
      Sampled H x empty e ∧ ∃ a ∈ H.X.acc? e, a.2.query := by
  obtain ⟨j,hj,rfl⟩ := shared_byte mem
  have lo : 2368 ≤ offset empty + j := by cases empty <;> simp [offset] <;> omega
  have hi : offset empty + j < 2384 := by cases empty <;> simp [offset] <;> omega
  obtain ⟨t,i,k,pc,a,ht,ev,kind,h⟩ := mail_access F
    (use.imp_right (fun h => ⟨empty,h⟩)) lo (by omega) ni hit
  cases kind with
  | safe away => exact (away _ h x _ lo (by omega) rfl).elim
  | init b =>
    obtain ⟨tx,rfl⟩ := same hj h
    exact .inl ⟨t,i,ht,tx,by rw [← tx]; exact ev⟩
  | publish b warp site =>
    obtain ⟨tx,rfl⟩ := same hj h
    exact .inr (.inl ⟨t,i,_,ht,tx,warp,by rw [← tx]; exact ev⟩)
  | @sample b _ _ q _ site query =>
    obtain ⟨tx,rfl⟩ := same hj h
    refine .inr (.inr ⟨⟨t,i,_,_,_,_,ht,tx,by rw [← tx]; exact ev⟩,?_⟩)
    rw [acc?,ev]
    refine ⟨_,rfl,?_⟩
    cases q with
    | ret => contradiction
    | wait c | test c => cases c <;> first | rfl | contradiction
  | payload lower upper pos write =>
    obtain ⟨i,_,eq⟩ := shared_byte h
    simp at eq
    omega

theorem bare_setup (F : Frame H) : BareSetup H where
  traffic _ _ _ _ hl _ use ni hit := (word_event F hl use ni hit).imp_right (Or.imp_right And.left)
  unique _ _ _ _ _ := unique_fresh F (noLateFresh H)
  ready _ _ _ _ := mail_ready F (barriers F)

theorem queries (F : Frame H) : Queries H := by
  intro x hx empty e h
  have ni : ¬H.X.IsInit e := by obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := h; exact not_init_own ev
  have whole (l) : H.X.In e l ↔ l ∈ shared x (offset empty) 8 := by rw [In,h.fp]
  have first : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (offset empty+0)) ∈
      shared x (offset empty) 8 := List.mem_map.mpr ⟨0,by decide,rfl⟩
  rcases word_event F first (.inr whole) ni ((whole _).mpr first) with
    ⟨_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩|⟨_,ok⟩
  · obtain ⟨_,_,_,_,_,_,_,_,ev'⟩ := h
    cases ev.symm.trans ev'
  · obtain ⟨_,_,_,_,_,_,_,_,ev'⟩ := h
    cases ev.symm.trans ev'
  exact ok

theorem bare_mail (F : Frame H) : BareMail H := by
  intro x hx l hl e wr ni hit
  obtain ⟨j,hj,rfl⟩ := shared_byte hl
  obtain ⟨t,i,k,pc,a,ht,ev,kind,raw⟩ := mail_access F (.inl wr) (by omega) (by omega) ni hit
  cases kind with
  | safe away => exact (away _ raw x _ (by omega) (by omega) rfl).elim
  | init b | publish b | sample b =>
    obtain ⟨i,hi,eq⟩ := shared_byte raw
    cases b <;> simp [offset] at eq <;> omega
  | @payload k o op low high pos write =>
    obtain ⟨i,hi,eq⟩ := shared_byte raw
    simp at eq
    simp only [Writes,acc?,ev,Option.any_some,Warp.writes_mapR] at wr
    obtain ⟨warp,v,rfl⟩ := write wr
    refine ⟨t,_,_,_,_,ht,eq.1.symm,warp,ev,?_⟩
    rw [address,ev]
    rfl

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.bare_setup
#print axioms Lachesis.FA4SplitContext.Tile.bare_mail
#print axioms Lachesis.FA4SplitContext.Tile.queries
