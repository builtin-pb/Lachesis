import Kernels.FA4SplitContext.InputMapsRest

/-! # A map operand occurs after the V acquire
Inverting this unit's own issue excludes the two direct transfer
kinds and both expectation records. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Maps
open Front Flow Prepare Exec Loader
open Dispatch (Location Record)
open Corr.Fix (Block)
open Partial (low high)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {B : Block c} {d e : H.E}
  {v : Val} {i j k addr : Nat} {ls : List Location}

private theorem record (iss : H.X.ev e=.own t (t,i) 0 (.issue .bulkMb))
    (rd : H.X.ev d=.unit e ⟨ls,.read .weak (.feed (.map addr)) v⟩) :
    ∃ r, (H.runs t)[i]?=some r ∧
      (⟨ls,.read .weak (.feed (.map addr)) v⟩ : Access Location Nat .unit) ∈ r.unit.flatten := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨_,_,eq,named,_⟩ := Prog.own_name hn iss
  cases eq
  obtain ⟨_,_,_,_,r,⟨fp,y⟩,_,hr,hx,link,same⟩ := Prog.unit_name hn rd
  cases named.symm.trans link
  refine ⟨r,hr,?_⟩
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  have mem : (⟨fp,y⟩ : Access Location Nat .unit) ∈ r.unit.flatten := List.mem_flatten.mpr
    ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  cases y <;> simp only [Op.mapR,Access.mk.injEq] at same
  all_goals try contradiction
  all_goals obtain ⟨rfl,h⟩ := same
  all_goals cases h
  exact mem

private theorem no_direct {src dst sig tail : List Location} {amt y w} :
    (⟨ls,.read .weak (.feed (.map addr)) v⟩ : Access Location Nat .unit) ∉
      (tileRec src dst sig tail amt y w).unit.flatten := by
  unfold tileRec
  split <;> simp [Access.signal]

theorem selected (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1) (hw : t.2.2.val/32=14)
    (iss : H.X.ev e=.own t (t,i) 0 (.issue .bulkMb))
    (rd : H.X.ev d=.unit e ⟨ls,.read .weak (.feed (.map addr)) v⟩) :
    ∃ B : Block c, Nonempty (Runner H B t) := by
  obtain ⟨r,hr,mem⟩ := record iss rd
  have ne : r.unit≠[] := by intro he; simp [he] at mem
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|gone
  · obtain ⟨B,owner⟩ := Soft.live_block H live
    obtain ⟨l,hx,⟨M⟩⟩ := Loader.runner F D G R ht owner
    obtain rfl := M.selected ht hx.symm hw iss hr (.inl ne)
    exact ⟨B,⟨M⟩⟩
  obtain ⟨_,P,ok⟩ := idle_path F D ht hw gone
  obtain ⟨_,_,_,get,sh⟩ := Combine.at_point P (ok.seen iss) hr
    (by rintro rfl; exact ne rfl)
  exact (ne (Quiet.idle _ (List.mem_of_getElem? get) sh)).elim

theorem acquired_at (M : Runner H B t) (band : Bands c p f t B.b j k)
    (iss : H.X.ev e=.own t (t,i) 0 (.issue .bulkMb))
    (rd : H.X.ev d=.unit e ⟨ls,.read .weak (.feed (.map addr)) v⟩) :
    ∃ q, Combine.Point M.path i q ∧ Acquired c p f t B.b k q := by
  obtain ⟨r,hr,mem⟩ := record iss rd
  have ne : r.unit≠[] := by intro he; simp [he] at mem
  obtain ⟨l,pt,place⟩ := M.find iss hr (.inl ne)
  refine ⟨_,pt,?_⟩
  cases place with
  | @k_open j hj =>
    obtain ⟨_,get⟩ := Index.k_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      M.ordinary (Runner.rounds hj)
    obtain ⟨_,rfl⟩ := pt.shape (M.get get) hr
    exact (ne rfl).elim
  | @k_copy j d hj hd =>
    obtain ⟨_,get⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (Runner.rounds hj) hd M.ordinary
    obtain ⟨_,_,rfl⟩ := pt.shape (M.get get) hr
    exact (no_direct mem).elim
  | @q_copy u d hu hd =>
    obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (low c B.b B.s) (high c B.b B.s) B.b hu hd
    obtain ⟨_,_,rfl⟩ := pt.shape (M.get get) hr
    exact (no_direct mem).elim
  | @v_open j hj =>
    obtain ⟨_,get⟩ := Index.v_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      M.ordinary (Runner.rounds hj)
    obtain ⟨_,rfl⟩ := pt.shape (M.get get) hr
    exact (ne rfl).elim
  | @v_copy j d hj hd =>
    obtain ⟨_,lo,hi,get⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      M.ordinary (Runner.rounds hj) hd
    exact acquired band M.ordinary (M.get get) lo hi

end Lachesis.FA4SplitContext.Tile.Input.Maps
#print axioms Lachesis.FA4SplitContext.Tile.Input.Maps.acquired_at
