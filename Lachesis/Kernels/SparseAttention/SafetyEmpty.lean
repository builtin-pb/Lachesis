import Kernels.SparseAttention.SafetyRecord

/-! # Empty clipped transfers

The copy has the numerical value of its corresponding source read. -/

namespace Lachesis.SparseAttention.Safety
open Front Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d}
    {t : Thread k} {i p : Nat} {e g : H.E}

private theorem empty_tile (he : (k.prog d).Executes H.runs H.X)
    (nums : Numbers H) {r : Rec} {y : Ev Loc} {a : Access Loc H.E .unit}
    (hr : (H.runs t)[i]? = some r) (tile : Tile r)
    (origin : H.X.ev g = .own t (t,i) 0 y)
    (ev : H.X.ev e = .unit g a) (none : H.X.fp e = []) :
    H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false) := by
  obtain ⟨ls,ld,lm,lf,n,v,w,rfl,hm⟩ := tile
  obtain ⟨u,rd,cp,sg,z,_,read,copy,paid,zero,one,all⟩ := he.tile_events hr
  obtain rfl := one _ _ origin
  rcases all _ _ ev with rfl|rfl|rfl|⟨nz,rfl⟩
  · exact ⟨Data.unit_read read,fun hw => by rw [Writes,acc?,read] at hw; cases hw⟩
  · refine ⟨Data.copy copy,fun _ => ?_⟩
    have hr : H.X.Reads rd := by rw [Reads,acc?,read]; rfl
    obtain ⟨_,ha⟩ := nums hr (Data.unit_read read).1
    rw [wv,acc?,copy]
    change (H.X.rv rd).owed = false
    rw [ha]; rfl
  · rw [Exec.fp,paid] at none
    exact (hm none).elim
  · rw [Exec.fp,zero nz] at none
    exact (nz none).elim

theorem empty (he : (k.prog d).Executes H.runs H.X)
    (nums : Numbers H) (ni : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) (none : H.X.fp e = []) :
    H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false) := by
  obtain ⟨t,i,r,hr,h⟩ := Memory.locate hm ni
  have safe := record he hr
  cases h with
  | @own p j a ev hy =>
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨fp,x⟩ := a
    rw [Exec.fp,ev] at none
    have weak := (safe.own st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx)).1 none
    cases x with
    | read s u v =>
      cases s <;> cases u <;> cases weak
      exact ⟨Data.read ev,fun hw => by rw [Writes,acc?,ev] at hw; cases hw⟩
    | nc v => exact ⟨nc_data ev,fun hw => by rw [Writes,acc?,ev] at hw; cases hw⟩
    | write s n =>
      cases s <;> cases weak
      exact ⟨Data.write ev,fun _ => by rw [wv,acc?,ev]; rfl⟩
    | _ => cases weak
  | @unit issue y a u j z ev origin hz eq =>
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨fp,x⟩ := a
    have empty : fp = [] := by rw [Exec.fp,ev] at none; exact none
    rcases (unit eq (safe.unit st (List.mem_of_getElem? hs) _
      (List.mem_of_getElem? hx))).1 empty with weak|tile
    · cases x with
      | read s u v =>
        cases s <;> cases u <;> cases weak
        exact ⟨Data.unit_read ev,fun hw => by rw [Writes,acc?,ev] at hw; cases hw⟩
      | write s n =>
        cases s <;> cases weak
        exact ⟨Data.unit_write ev,fun _ => by rw [wv,acc?,ev]; rfl⟩
      | _ => cases weak
    · exact empty_tile he nums hr tile origin ev none

end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.empty
