import Kernels.FA4Backward.Main.LoadReadVisit
import Kernels.FA4Backward.GlobalValid
import Proofs.Kit.ByLocation

/-! # The numeric values of asynchronous writes

A copy returns the source read's value, even for a partial execution.
All sources here are global. Global writes and the relevant initial
bytes cannot supply an object. The argument does not presuppose that
the shared locations are fed.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


private theorem numeric_source (D : Setup S) (ok : H.Sound)
    {fp ls : List Place} {e o : H.E}
    (src : H.X.ev e = .unit o ⟨ls,.read .weak (.feed .src) v⟩)
    (dst : H.X.ev x = .unit o ⟨fp,.copy e⟩)
    (heap : ∀ l, H.X.In e l → H.X.space l = .global) :
    H.X.Data x ∧ ¬H.X.Reads x ∧ ∃ n, H.X.wv x = .num n := by
  refine ⟨Data.copy dst,by simp [Reads,acc?,dst,Op.reads],?_⟩
  have rd : H.X.Reads e := by rw [Reads,acc?,src]; rfl
  have eq : H.X.wv x = H.X.rv e := by rw [wv,acc?,dst]
  rw [eq]
  apply (H.ok.wf.rv_wf _ rd).number
  intro w l rf
  exact History.global_plain D ok rd.not_init w l rf
    (heap l (H.ok.wf.rf_wf _ _ _ rf).2.2.2)

theorem Writer.data (w : Writer D H pos t a i j x) (path : Evidence D H pos)
    (ok : H.Sound) :
    H.X.Data x ∧ ¬H.X.Reads x ∧ ∃ n, H.X.wv x = .num n := by
  obtain ⟨_,o,hr,own,part⟩ := w.event
  obtain ⟨ev,body⟩ := unitOf_some part
  unfold Tile.record at hr
  obtain ⟨o',e,b,s,f,_,read,copy,sig,zero,only,cover⟩ := tile_events path.runs hr
  have eq := only _ _ own
  subst o'
  have wr := w.writes
  have num := w.numeric
  rcases cover x ev body with rfl|rfl|rfl|⟨ne,rfl⟩
  · simp [Writes,acc?,read,Op.writes] at wr
  · refine numeric_source D ok read copy ?_
    intro l hit
    rw [In,fp_unit read] at hit
    have turn := w.turn
    unfold work at turn
    have valid := a.valid w.active (i:=firstTile D t+i) (by omega) w.split
    obtain ⟨_,_,_,_,_,loc,_⟩ := valid.initialized (D:=D) hit
    change H.X.space (l.1,l.2) = _
    rw [loc]
    exact H.global _
  · rw [obj_unit sig] at num
    cases num
  have fill := zero ne
  exact ⟨Data.unit_write fill,by simp [Reads,acc?,fill,Op.reads],
    0,by rw [wv,acc?,fill]⟩

theorem StatFill.data (w : StatFill D H pos t z i x) (path : Evidence D H pos)
    (ok : H.Sound) :
    H.X.Data x ∧ ¬H.X.Reads x ∧ ∃ n, H.X.wv x = .num n := by
  obtain ⟨_,_,_,_,_,_,src,dst,_⟩ := w.signal path
  refine numeric_source D ok src dst ?_
  intro l hit
  rw [In,fp_unit src] at hit
  cases bytes : bytesAt D.A.ℓ (source D t (statBuffer z) (firstTile D t+i)) 512 with
  | none => simp [Setup.localBytes,bytes] at hit
  | some ls =>
    simp only [Setup.localBytes,bytes,Option.getD_some,D.inv.mapped_bytes D.ls bytes] at hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    exact H.global _

theorem Visit.data (a : Visit D H pos c p x) (path : Evidence D H pos) (ok : H.Sound) :
    H.X.Data x ∧ (H.X.Writes x → ¬H.X.Reads x ∧ ∃ n, H.X.wv x = .num n) := by
  cases a with
  | tile w =>
    obtain ⟨hd,other⟩ := w.data path ok
    exact ⟨hd,fun _ => other⟩
  | store w =>
    obtain ⟨_,_,v,ev⟩ := w.event
    exact ⟨Data.write ev,fun _ => ⟨by simp [Reads,acc?,ev,Op.reads],
      v,by rw [wv,acc?,ev]; rfl⟩⟩
  | fill w =>
    obtain ⟨hd,other⟩ := w.data path ok
    exact ⟨hd,fun _ => other⟩
  | bulk r =>
    obtain ⟨_,_,_,ev⟩ := r.event
    exact ⟨Data.unit_read ev,fun wr => by simp [Writes,acc?,ev,Op.writes] at wr⟩
  | operand b =>
    obtain ⟨_,_,_,_,_,_,_,_,_,ev⟩ := b.read
    exact ⟨Data.unit_read ev,fun wr => by simp [Writes,acc?,ev,Op.writes] at wr⟩
  | use r =>
    obtain ⟨_,_,_,_,_,_,_,_,_,ev⟩ := r.read
    exact ⟨Data.read ev,fun wr => by simp [Writes,acc?,ev,Op.writes] at wr⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Visit.data
