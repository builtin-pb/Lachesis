import Kernels.FA4SplitContext.InputHealthSteps
import Kernels.FA4SplitContext.InputUnitRead

/-! # A V descriptor lookup cannot fail, even in an unfinished run

The packet for the elected lane contains the issue alone. For V this
uses the ordered descriptor edits through `Runner.mapped`. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Health
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {e : Env Reg Location} {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Loader
open Partial (high low)
variable {r : Record}

private theorem copied {x off amt idx : Nat} (pkt : Bank.Packet x off amt idx r) :
    Ev.fail ∉ r.own.flatten := by
  cases pkt <;> simp [tileRec,Strip.indirectRec]

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (U : H.Units) (pres : H.Present t) (ht : t.1.val=1)
include F D G R U pres ht

set_option maxHeartbeats 1400000 in
private theorem loader_packet (hr : (H.runs t)[i]?=some r) (hw : t.2.2.val/32=14)
    (first : r.own[0]? = some [.issue .bulkMb]) (ne : r.unit ≠ []) :
    Ev.fail ∉ r.own.flatten := by
  obtain ⟨z,mark⟩ := pres (i:=i) (j:=0) (k:=0) (x:=.issue .bulkMb)
    (by rw [ownAt,hr]; simp [first])
  obtain ⟨B,⟨M⟩⟩ := Async.elected F D G R ht hw ⟨i,_,r,mark,hr,ne⟩
  obtain ⟨_,pt,place⟩ := M.find mark hr (.inl ne)
  cases place with
  | @k_open j hj =>
    obtain ⟨_,get⟩ := Index.k_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      M.ordinary (Runner.rounds hj)
    obtain ⟨_,rfl⟩ := pt.shape (M.get get) hr
    exact (ne rfl).elim
  | @k_copy j d hj hd =>
    obtain ⟨_,get⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (Runner.rounds hj) hd M.ordinary
    exact copied (Runner.packet pt hr get)
  | @q_copy u d hu hd =>
    obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (low c B.b B.s) (high c B.b B.s) B.b hu hd
    exact copied (Runner.packet pt hr get)
  | @v_open j hj =>
    obtain ⟨_,get⟩ := Index.v_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      M.ordinary (Runner.rounds hj)
    obtain ⟨_,rfl⟩ := pt.shape (M.get get) hr
    exact (ne rfl).elim
  | @v_copy j d hj hd =>
    obtain ⟨_,lo,hi,get⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      M.ordinary (Runner.rounds hj) hd
    exact copied (Runner.mapped U pt hr mark lo hi get)

theorem from_path {n : Nat} (cert : Corr.Fix.FitsRun H t xs n)
    (limit : n ≤ 479281) (chk : Checked t xs) :
    (H.runs t).length ≤ 479281 ∧ ∀ (e : H.E) q k, H.X.ev e ≠ .own t q k .fail := by
  obtain ⟨_,P,ok⟩ := cert
  refine ⟨(ok.issued pres).1.trans limit,?_⟩
  intro e q k ev
  obtain ⟨i,j,rfl,at_⟩ := H.own ev
  obtain ⟨r,hr,st⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨ys,hy,hj⟩ := Option.bind_eq_some_iff.mp st
  have bad : Ev.fail ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hy,List.mem_of_getElem? hj⟩
  have step : P.pre[i]? = some r := by
    simpa only [P.steps_eq,ok.clear pres,List.append_nil] using hr
  obtain ⟨u,x,hx,rfl⟩ := P.along.cover step (by rintro rfl; simp at bad)
  obtain ⟨_,get,_,shape,reply⟩ := action P hx
  cases Option.some.inj (get.symm.trans hr)
  have mem : x ∈ xs := by rw [P.script_eq]; exact List.mem_append_left _ (List.mem_of_getElem? hx)
  rcases chk x mem shape reply with no|⟨hw,first,ne⟩
  · exact no bad
  exact loader_packet F D G R U pres ht hr hw first ne bad

end Lachesis.FA4SplitContext.Tile.Input.Health
#print axioms Lachesis.FA4SplitContext.Tile.Input.Health.from_path
