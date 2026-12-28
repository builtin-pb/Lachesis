import Kernels.FA4Backward.Main.ComputeValueRows
import Kernels.FA4Backward.Main.ComputeValueStats
import Kernels.FA4Backward.Main.LoadReadValue

/-! # The final statistic at a copy destination

The same ownership fact that fixes the final statistic also supplies
the stream ordering needed for the load. The loading thread and the
compute lane have the same CTA, so use the latter's table index. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {x : Buffer} {i k a : Nat} {v : Val} {o r w : H.E} {q : S.Thread × Nat}

theorem StatOrigin.prior (origin : StatOrigin D H) (h : Active D t)
    (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles)
    (read : H.X.ev r = .unit o
      ⟨D.localBytes t (Load.source D t x i) 512,.read .weak (.feed .src) v⟩) :
    ∀ s, H.X.Writes s → ¬H.X.IsInit s → H.X.Overlap s r →
      ∃ u : S.Thread, H.X.thOf s = some u ∧ u.1.val = 0 := by
  have hi' := (Load.inside h hx hi).1
  have lo : D.c.base x ≤ Load.source D t x i := by unfold Load.source Load.origin; omega
  obtain ⟨_,ls,bytes,_⟩ := D.inv.buffer_bytes D.ls D.adm (x:=x)
    (o:=Load.source D t x i-D.c.base x) (n:=512) (by decide) (by omega)
  rw [Nat.add_sub_of_le lo] at bytes
  rintro s wr ne ⟨l,hit,here⟩
  rw [In,fp_unit read] at here
  simp only [Setup.localBytes,bytes,Option.getD_some,D.inv.mapped_bytes D.ls bytes] at here
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp here
  obtain ⟨j,hj,loc⟩ := mapM_mem bytes _ ha
  rw [List.mem_range] at hj
  let off := Load.source D t x i+j-D.c.base x
  have atByte : D.A.ℓ.allocLoc 1 (D.c.base x+off) = some a := by
    rw [show D.c.base x+off = Load.source D t x i+j by unfold off; omega]
    exact loc
  obtain ⟨u,pre,who⟩ := origin x hx s a off (by unfold off; omega) atByte wr ne hit
  exact ⟨u,who,pre.launch⟩

theorem Producer.delivered (p : Producer D)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (cf : Confined D.c D.A.ℓ H.X) (origin : StatOrigin D H)
    (h : Active D t) (same : block t = block p.t) (hx : x = .dot ∨ x = .log₂)
    (own : H.X.ev o = .own t q k (.issue .bulkMb))
    (read : H.X.ev r = .unit o ⟨D.localBytes t
      (Load.source D t x (firstTile D p.t+p.i)) 512,.read .weak (.feed .src) v⟩)
    (copy : H.X.ev w = .unit o ⟨sharedBytes (block t) a 512,.copy r⟩) :
    let e := element D p.t p.i p.g p.j
    ∃ z, (H.X.wv w).part 32 p.column = some z ∧
      Backward.Final D.A.ℓ H.X (statistic D.c x (Load.batch D p.t) e.h e.i) 4 z := by
  have fields (b h q : Nat) : ∃ z, b < D.c.batch → h < D.c.channels .q → q < D.c.queries →
      Backward.Final D.A.ℓ H.X (statistic D.c x b h q) 4 z := by
    by_cases ok : b < D.c.batch ∧ h < D.c.channels .q ∧ q < D.c.queries
    · obtain ⟨d,l,_,dot,log⟩ := row D all hc cf origin ok.1 ok.2.1 ok.2.2
      rcases hx with rfl|rfl
      · exact ⟨d,fun _ _ _ => dot⟩
      exact ⟨l,fun _ _ _ => log⟩
    exact ⟨0,fun hb hh hq => (ok ⟨hb,hh,hq⟩).elim⟩
  choose f valid using fields
  have hi := tile_lt p.turn
  have fin := Load.final_words (x:=x) (H:=H) (f:=f) h hi
    (fun b hb a ha z hz => valid b a z hb ha hz)
  have result := Load.delivered h hx hi own read copy
    (origin.prior h hx hi read) fin p.column_lt
  have here := fin _ p.column_lt
  have addr : Load.source D t x (firstTile D p.t+p.i) =
      Load.source D p.t x (firstTile D p.t+p.i) := by
    unfold Load.source Load.origin Load.pack Load.batch
    rw [same]
  rw [addr,p.statistic_eq x] at here
  exact ⟨_,result,here⟩

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Producer.delivered
