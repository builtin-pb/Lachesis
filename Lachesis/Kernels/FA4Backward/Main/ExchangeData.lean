import Kernels.FA4Backward.Main.ExchangeOverlap
import Kernels.FA4Backward.Main.PortProtect
import Proofs.Kit.ByLocation

/-! # All live writes of the derivative exchange carry numbers

The peer writes copy the local outgoing page. Only ordinary writes
can overlap the source, so this argument needs no assumption about
the values available in the destination. -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 680000

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
  {t : S.Thread} {e y w rd o a : H.E} {i j c p : Nat}

structure Timeline (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) : Prop where
  supply : ∀ {i e c p}, Reader D H pos i e → H.X.In e (some 1,sm c p) →
    ∃ w, Writer D H pos i w ∧ H.X.In w (some 1,sm c p)
  pair : ∀ {i j w e c p}, Writer D H pos i w → Reader D H pos j e →
    H.X.In w (some 1,sm c p) → H.X.In e (some 1,sm c p) →
    (i ≤ j → H.X.Cause w e) ∧ (j < i → H.X.Cause e w)
  reuse : ∀ {i j w y c p}, Writer D H pos i w → Writer D H pos j y →
    H.X.In w (some 1,sm c p) → H.X.In y (some 1,sm c p) →
    i < j → H.X.Cause w y
  lifetime : S.prog.Complete H.runs → ∀ {i e c p}, H.X.Remote e (some 1,sm c p) →
    (Writer D H pos i e ∨ Reader D H pos i e) → H.X.InLifetime (H.X.home (some 1,sm c p)) e


theorem Writer.data (x : Writer D H pos i e) :
    H.X.Data e ∧ H.X.Writes e ∧ ¬ H.X.Reads e ∧ ¬ H.X.IsInit e := by
  cases x with
  | put q =>
    obtain ⟨_,_,ev⟩ := q.own
    exact ⟨Data.write ev,by rw [Writes,acc?,ev]; rfl,
      by simp [Reads,acc?,ev,Op.reads],not_init_own ev⟩
  | peer q =>
    exact ⟨Data.copy q.cp,by rw [Writes,acc?,q.cp]; rfl,
      by simp [Reads,acc?,q.cp,Op.reads],by simp [IsInit,q.cp]⟩

theorem Reader.data (x : Reader D H pos i e) :
    H.X.Data e ∧ H.X.Reads e ∧ ¬ H.X.Writes e := by
  cases x with
  | copy q =>
    obtain ⟨_,ev⟩ := q.rd
    exact ⟨Data.unit_read ev,by rw [Reads,acc?,ev]; rfl,by simp [Writes,acc?,ev,Op.writes]⟩
  | mma q =>
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := q.read
    exact ⟨Data.unit_read ev,by rw [Reads,acc?,ev]; rfl,by simp [Writes,acc?,ev,Op.writes]⟩

theorem Reader.zone (x : Reader D H pos i e) {l : Place} (hit : H.X.In e l) :
    ∃ c p, l = (some 1,sm c p) ∧ range p := by
  have shared : ∃ c p, l = (some 1,sm c p) := by
    cases x with
    | copy q =>
      obtain ⟨_,ev⟩ := q.rd
      rw [In,Load.source_fp ev] at hit
      obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp hit
      exact ⟨_,_,eq.symm⟩
    | mma q =>
      obtain ⟨_,_,_,_,_,_,_,ev⟩ := q.read
      rw [In,fp_unit ev] at hit
      obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨_,_,_,_,_,_,rfl⟩ := mem_sharedFp.mp mem
      rw [q.who.active.launch,Launches.byte_own (by simp [sm_eq])]
      exact ⟨_,_,rfl⟩
  obtain ⟨c,p,rfl⟩ := shared
  refine ⟨c,p,rfl,?_⟩
  unfold range Traffic.AreaDS
  cases x with
  | copy q =>
    have := q.source hit
    omega
  | mma q =>
    have := q.half
    have := operand_span q hit
    omega

theorem writer_of (path : Load.Evidence D H pos) (hp : range p)
    (ni : ¬ H.X.IsInit e) (hit : H.X.In e (some 1,sm c p)) (wr : H.X.Writes e) :
    ∃ i, Writer D H pos i e := by
  obtain ⟨i,a|b⟩ := classify path hp ni hit
  · exact ⟨i,a⟩
  exact (b.data.2.2 wr).elim

theorem Move.number (x : Move D H pos t i o rd w a) (path : Load.Evidence D H pos) :
    ∃ n, H.X.wv w = .num n := by
  have read : Reader D H pos i rd := .copy x
  rw [show H.X.wv w = H.X.rv rd by rw [wv,acc?,x.cp]]
  apply (H.ok.wf.rv_wf _ read.data.2.1).number
  intro y l rf
  obtain ⟨wr,_,hit,here⟩ := H.ok.wf.rf_wf y l rd rf
  obtain ⟨c,p,rfl,hp⟩ := read.zone here
  by_cases ini : H.X.IsInit y
  · exact Port.unused (c:=c) (p:=p) (mem_sharedBytes.mpr ⟨0,by decide,rfl⟩) ini hit
  obtain ⟨_,writer⟩ := writer_of path hp ini hit wr
  cases writer with
  | put q =>
    obtain ⟨_,_,store⟩ := q.own
    simp [wv,acc?,store,Op.mapR,Val.obj]
  | peer q => exact (apart_copy q x hit here).elim

theorem Writer.number (a : Writer D H pos i e) (path : Load.Evidence D H pos) :
    ∃ n, H.X.wv e = .num n := by
  cases a with
  | put q =>
    obtain ⟨_,v,ev⟩ := q.own
    exact ⟨v,by rw [wv,acc?,ev]; rfl⟩
  | peer q => exact q.number path

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Writer.number
