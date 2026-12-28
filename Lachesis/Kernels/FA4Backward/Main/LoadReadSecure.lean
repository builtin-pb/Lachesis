import Kernels.FA4Backward.Main.LoadReadData
import Kernels.FA4Backward.Main.LifeMatrix

/-! # Matched sources and the remote-access boundary -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


theorem Visit.cover (site : Visit D H pos c p x) (path : Evidence D H pos) (ok : H.Sound)
    (hit : H.X.In x (some 1,sm c p)) (rd : H.X.Reads x) :
    ∃ y, H.X.Writes y ∧ ¬ H.X.IsInit y ∧ H.X.In y (some 1,sm c p) ∧
      y ≠ x ∧ H.X.Cause y x := by
  have no : ¬ H.X.Writes x := fun wr => ((site.data path ok).2 wr).1 rd
  cases site with
  | tile w => exact (no w.writes).elim
  | store w => exact (no w.writes).elim
  | fill w => exact (no w.writes).elim
  | operand b =>
    obtain ⟨_,y,w,here⟩ := b.filled path
    obtain ⟨_,_,_,_,part⟩ := w.event
    obtain ⟨_,ev⟩ := unitOf_some part
    exact ⟨y,w.writes,by simp [IsInit,ev],here,fun eq => no (eq ▸ w.writes),
      b.receives path w hit here (Nat.lt_succ_self _)⟩
  | bulk r =>
    obtain ⟨_,_,y,w,here⟩ := r.covered path hit
    obtain ⟨_,_,_,ev⟩ := w.event
    exact ⟨y,w.writes,by simp [IsInit,ev],here,fun eq => no (eq ▸ w.writes),
      (r.from_store path w hit here le_rfl).1⟩
  | use r =>
    obtain ⟨y,wr,ni,here,via⟩ := r.covered path hit
    exact ⟨y,wr,ni,here,fun eq => no (eq ▸ wr),via⟩

private theorem not_remote (remote : H.X.Remote x (some 1,sm c p))
    (h : Active D t) (cta : block t = c) (src : AtIssue H t n x) : False := by
  apply remote.2.2.2
  rw [Life.origin h src,Life.home_shared,cta]

theorem Visit.lifetime (site : Visit D H pos c p x) (path : Evidence D H pos)
    (done : S.prog.Complete H.runs)
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (remote : H.X.Remote x (some 1,sm c p)) :
    H.X.InLifetime (H.X.home (some 1,sm c p)) x := by
  have hit := remote.2.1
  cases site with
  | tile w =>
    obtain ⟨_,_,_,own,part⟩ := w.event
    exact (not_remote remote w.active (w.contains path.runs hit).1 ⟨_,_,_,own,.inr part⟩).elim
  | store w =>
    obtain ⟨_,_,_,own⟩ := w.event
    exact (not_remote remote w.active (w.bay hit).1.cta ⟨_,_,_,own,.inl rfl⟩).elim
  | fill w =>
    obtain ⟨_,_,_,own,part⟩ := w.instruction
    exact (not_remote remote w.ticket.active (w.region path.runs hit).1
      ⟨_,_,_,own,.inr part⟩).elim
  | bulk r =>
    obtain ⟨_,_,own,ev⟩ := r.event
    exact (not_remote remote r.active (r.bay hit).cta ⟨_,_,_,own,.inr (by rw [issueOf,ev])⟩).elim
  | use r =>
    obtain ⟨_,_,_,_,_,_,_,_,_,own⟩ := r.read
    exact (not_remote remote r.active (r.region hit).1 ⟨_,_,_,own,.inl rfl⟩).elim
  | operand b =>
    obtain ⟨_,_,_,_,_,own,_,tracked,_,ev⟩ := b.read
    exact Life.operand (fun t h => path.emb h) rounds path.runs done path.proto
      b.who.active b.who.role b.who.even b.who.elect b.peer own tracked ev remote

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Visit.cover
#print axioms Lachesis.Backward.Main.Load.Visit.lifetime
