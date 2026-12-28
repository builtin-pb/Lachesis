import Kernels.FA4SplitContext.InputLowBarriers
import Kernels.FA4SplitContext.CorrLowObject
import Proofs.Kit.Phase

/-! # Values at parity tests in any admitted prefix

A parity test reads one whole write. Its source can be either the
creation of the word or a sender, including a copy completion. Both
kinds of writes return mbarrier states. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow Exec Corr.Fix.Overlay
open Corr.Fix.Output (atByte)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j o : Nat} {w d z : H.E}

private theorem update {n : Nat} {tx : Int} {v : Val}
    (h : (Upd.mbStep n tx v).isSome) : ∃ s, (Upd.mbStep n tx v).getD v=.mbar s := by
  obtain ⟨y,eq⟩ := Option.isSome_iff_exists.mp h
  rw [eq]
  cases v <;> simp [Upd.mbStep] at eq
  obtain ⟨_,rfl⟩ := eq
  exact ⟨_,rfl⟩

theorem state (send : Low.Sender H x o w) (good : ∀ op ∈ H.X.acc? w, op.2.defined) :
    ∃ s, H.X.wv w=.mbar s := by
  rcases send with ⟨_,_,n,tx,v,_,_,_,st⟩|⟨_,_,_,_,n,tx,v,_,_,_,ev,_⟩
  · rw [wv,acc?,st.event]
    simp only [acc?,st.event,Option.mem_some_iff,forall_eq'] at good
    exact update (n:=n) (tx:=tx) (v:=v) good
  rw [wv,acc?,ev]
  simp only [acc?,ev,Option.mem_some_iff,forall_eq'] at good
  exact update (n:=n) (tx:=tx) (v:=v) good

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (ok : Low.slot o)
  (legal : ∀ ⦃a⦄, Low.Sender H x o a → ∀ op ∈ H.X.acc? a, op.2.defined)
include F D G R ok legal

theorem returned (fresh : Low.Initial H x o z) (rd : H.X.Reads d)
    (fp : H.X.fp d=shared x o 8) : ∃ s, H.X.rv d=.mbar s := by
  classical
  have hm := object F D G R ok fresh
  have same : H.X.SameFp d z := fun _ => by rw [In,In,fp,fresh.fp]
  obtain ⟨_,_,_,_,init⟩ := hm.init
  have changes : ∀ a ∈ traffic H x o, H.X.Reads a ∧ H.X.Writes a ∧
      ¬H.X.IsInit a ∧ H.X.SameFp a z := by
    intro a ha
    obtain ⟨r,w,eq⟩ := (traffic_iff.mp ha).reading
    exact ⟨r,w,r.not_init,fun _ => by rw [In,In,eq,fresh.fp]⟩
  obtain ⟨l,here⟩ := hm.byte
  have use := (same _).mpr here
  rcases LemSync.mb_src H.ok hm.writes init hm.first changes hm.strong rd same rd.not_init with
    all|⟨w,hw,_,_,all⟩
  · have val := (LemSync.mb_init init).2.2
    exact ⟨_,(H.ok.rv_src rd all use (by rw [val];rfl)).trans val⟩
  have h := traffic_iff.mp hw
  obtain ⟨s,val⟩ := state h (legal h)
  exact ⟨s,(H.ok.rv_src rd all use (by rw [val];rfl)).trans val⟩

theorem defined (small : j<272) (place : atByte x j ∈ shared x o 8)
    (ni : ¬H.X.IsInit d) (mem : H.X.IsMemOp d) (hit : H.X.In d (atByte x j)) :
    ∀ op ∈ H.X.acc? d, op.2.defined := by
  rcases barrier F D G R small ok place mem ni hit with fresh|⟨ob,fp,z,hz,_⟩
  · obtain ⟨_,_,_,_,ev⟩ := fresh
    simp [acc?,ev,Op.defined]
  by_cases wr : H.X.Writes d
  · rcases Low.write F ok wr ni place hit with fresh|send
    · obtain ⟨_,_,_,_,ev⟩ := fresh
      simp [acc?,ev,Op.defined]
    exact legal send
  have rd := mem.resolve_right wr
  obtain ⟨s,value⟩ := returned F D G R ok legal hz rd fp
  rcases Low.access F ok.1 ok.small ni (.inr (.inl ob)) place hit with
    ⟨_,_,_,_,_,_,_,_,stage,act⟩|sig
  · cases act with
    | fresh | arrived => exact (wr (by rw [Writes,acc?,stage.event];rfl)).elim
    | query o q v sample =>
      have ev := stage.event
      have eq := (show H.X.rv d = v by rw [rv,acc?,ev]; rfl).symm.trans value
      rw [eq] at ev
      simp only [acc?,ev,Option.mem_def,Option.some.injEq]
      rintro _ rfl
      cases q with
      | ret => contradiction
      | test c | wait c => cases c <;> first | contradiction | rfl
  exact (wr (Low.Sender.reading (.inr sig)).2.1).elim

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.defined
