import Kernels.FA4Backward.Main.ComputeValueAll
import Kernels.FA4Backward.Main.ComputeValueSource
import Kernels.FA4Backward.Main.ComputeValueEndpoints

/-! # Preceding numerical writes for every tensor read

For definedness of an A read it already suffices that the score was
written. The stronger result identifying the precise packed writer
is proved from the complete calculation separately. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x y d r c k n g z : Nat}
  {a e : H.E} {w : Grad} {op : AsyncOp}

theorem by_header (path : Load.Evidence D H pos) (root : Pairing D t c)
    (head : Header D H pos t u n k) (act : Data D H pos c r d e u n op)
    (step : Destination D t z k)
    (row : r < 128) (lo : z ≤ d) (up : d < z+(if z=64 then 64 else 128)) :
    Covered H c r d e := by
  obtain ⟨p,i,seen,lt⟩ := head.sent
  obtain ⟨_,src,wr⟩ := cell_writer path root step seen lt row lo up
  exact src.covers wr (src.feed path act head le_rfl)

theorem fetch_covered (path : Load.Evidence D H pos) (root : Pairing D t c)
    (s : Fetch D H pos u c r d e i x g) : Covered H c r d e := by
  have step := stat_intro (s.turn.trans_eq (root.turn s.cta)) s.axis
  have head := stat_header path root.toSelected s.act.active (s.cta.trans root.rank) (by omega)
    s.role s.turn s.act.here (read_ready D u i x g)
  have := s.half
  have := s.lo
  have := s.hi
  exact by_header path root head s.act step s.row (by omega) (by split <;> omega)

theorem final_covered (path : Load.Evidence D H pos) (root : Pairing D t c)
    (s : Burst D H pos u c r d e w g) : Covered H c r d e := by
  have head := final_header path root.toSelected s.act.active (s.cta.trans root.rank)
    (by omega) s.role w g s.act.here
  have step := final_intro root.active w
  exact by_header path root head s.act step s.row s.lo (by have := s.hi; split_ifs at * <;> omega)

theorem query_covered (path : Load.Evidence D H pos) (root : Pairing D t c)
    (s : Query D H pos u c r d e i g) : Covered H c r d e := by
  have head := query_header path root.toSelected s.act.active (s.cta.trans root.rank) (by omega)
    s.role s.turn s.act.here (by omega)
  exact by_header path root head s.act
    (.query (s.turn.trans_eq (root.turn s.cta)) (by decide) (by decide)) s.row s.lo s.hi

theorem factor_covered (path : Load.Evidence D H pos) (root : Pairing D t c)
    (s : Factor D H pos t c r d e i x j) : Covered H c r d e := by
  have step := stat_intro s.turn s.axis
  have earlier : lastStat i x < kvAt D t i x j := by
    unfold lastStat kvAt scoreAt gvAt dvAt dkAt
    split_ifs <;> omega
  have := s.lo
  have := s.hi
  have := s.chunk
  obtain ⟨w,src,wr⟩ := cell_writer path root step s.act.here
    (by unfold site; omega) s.row (d:=d) (by omega) (by split <;> omega)
  obtain ⟨p,act⟩ := src.as_product
  have := consumer_lower D t x le_rfl s.turn j
  exact src.covers wr (to_packed (product:=p) (x:=x) path root.toSelected act s.act s.turn
    le_rfl (by unfold site; omega))

theorem supplied (path : Load.Evidence D H pos) (c r d : Nat) :
    Supplied H (some 1,.cell c r d) := by
  intro e visit pay read
  have full := census (D:=D) (H:=H) (pos:=pos) (fun _ h => path.emb h)
  obtain ⟨_,_,_,x⟩ := full.numerical visit pay
  obtain ⟨t,root⟩ := x.pairing
  obtain ⟨_,tag⟩ := x.label.item root x
  cases tag with
  | matrix a => exact matrix_covered path root a read
  | fetch a => exact fetch_covered path root a
  | query a => exact query_covered path root a
  | burst a => exact final_covered path root a
  | factor a => exact factor_covered path root a
  | put a => exact (pay.2.2 read a.writes).elim

theorem protect (path : Load.Evidence D H pos)
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (c r d : Nat) :
    H.X.Protected (some 1,.cell c r d) (S.prog.Executes H.runs H.X ∧ S.prog.Complete H.runs) := by
  have cell : CellPlace (some 1,.cell c r d) := ⟨_,_,_,rfl⟩
  have full := census (D:=D) (H:=H) (pos:=pos) (fun _ h => path.emb h)
  exact (endpoints path).protect (D:=D) cell (full.places cell)
    (supplied path c r d) (ordered path c r d)
    (fun done {_} remote => lifetime path rounds done.2 remote)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.protect
