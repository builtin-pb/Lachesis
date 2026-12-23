import Proofs.Snapshot.Fp8Gemm.CLC.Requests
import Proofs.Snapshot.Fp8Gemm.Traffic.Scalar
import Proofs.Snapshot.Fp8Gemm.CLC.Observe

/-! # Classifying every thread that can read a multicast response -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x : Actor} {i j k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f : E} {m : Nat}
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

open Traffic

theorem reader {p : Loc} (rd : G.Reads e) (thread : G.IsThread e)
    (inData : p ∈ dataBytes ℓ u r i) (point : G.In e p) :
    ∃ x : Actor, ∃ j, x.1.1 = r ∧ reading v u x j e := by
  have pure : ¬G.Writes e := by
    intro wr
    obtain ⟨t,m,k,a,he⟩ := thread
    obtain ⟨_,_,put⟩ := data_cover v u wr (by simp [Exec.IsInit,he]) inData point
    obtain ⟨_,_,_,_,hw⟩ := data_event v u put
    cases he.symm.trans hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp inData
  have lt := List.mem_range.mp hj
  have range : 352 ≤ Scheduler.payload i+j ∧ Scheduler.payload i+j < 384 := by
    unfold Scheduler.payload Scheduler.slot
    omega
  obtain ⟨t,k,out,pos,row,read⟩ := Inspects.record v.index.atName rd thread point pure
  obtain ⟨home,look⟩ := examines (u := t.1) (t := t.2) h (v.run t) (v.start t) read row
  have active : Interaction.load.Hit out ∧ Job.payloadPC ((v.run t).st k).pc := by
    cases look with
    | load a b =>
      rcases b with p|p|p
      · exact ⟨a,p.1⟩
      · omega
      omega
    | _ => omega
  have site := (v.log t).load row active.1 active.2
  have same : InCluster ℓ u t := by
    unfold InCluster
    rw [← home]
    exact (h.member u.isLt r.isLt).2.2
  obtain ⟨x,rfl⟩ := place_covers h same
  rw [place_job] at site
  obtain ⟨busy,m,le,eq⟩ := site
  have role := reader_iff.mpr busy
  subst k
  obtain ⟨_,_,out'⟩ := load_row v u role le row
  rw [out'] at row
  have rank : x.1.1 = r := by
    apply Fin.ext
    rw [← place_rank h u x,← home]
    exact (h.member u.isLt r.isLt).2.1
  exact ⟨x,m,rank,role,le,v.index.singleton pos row⟩

theorem unit_of_issue (issued : v.name e = .own (S 0) (begin v u 0 i+26) 0 r)
    (valid : i ≤ (B (manager 0)).last)
    (link : G.issueOf f = some e) (wr : G.Writes f) (pure : ¬G.Reads f) :
    deposits v u r i f := by
  obtain ⟨op,atF⟩ : ∃ op, G.ev f = .unit e op := by
    cases h : G.ev f <;> simp [Exec.issueOf,h] at link
    subst e
    exact ⟨_,rfl⟩
  obtain ⟨t,k,b,j,_,_,nm,_,_,src,_⟩ := Prog.unit_name v.index.atName atF
  cases src.symm.trans issued
  have pos : (v.name f).record = some (S 0,begin v u 0 i+26) := by rw [nm]; rfl
  obtain ⟨r',put | ready⟩ := classify_sent v u wr valid pos
  · have eq : r' = r := Fin.ext (Name.unit.inj (put.2.symm.trans nm)).2.2.1
    exact eq ▸ put
  rw [← turn_index i] at ready
  obtain ⟨_,_,_,_,_,hz⟩ := reply_event v u ready
  exact (pure (by rw [Exec.Reads,Exec.acc?,hz]; rfl)).elim

end Lachesis.Gemm.CLC
