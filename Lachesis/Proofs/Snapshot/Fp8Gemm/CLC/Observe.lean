import Proofs.Snapshot.Fp8Gemm.CLC.Recycle
import Proofs.Snapshot.Shared.Protocol.Version

/-! # Each byte of a loaded response has the same unique source -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {n i : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {m : Nat} {s : Fin 2} {w : Key}

theorem by_age {l : Loc} (wr : G.Writes e) (real : ¬ G.IsInit e)
    (atL : l ∈ dataBytes ℓ u r (turn s n)) (touch : G.In e l) :
    ∃ m, deposits v u r (turn s m) e := by
  obtain ⟨i,same,hit⟩ := data_cover v u wr real atL touch
  rw [slot_turn] at same
  have eq : cell i = s := Fin.ext same
  exact ⟨i/2,by rw [← eq,turn_index]; exact hit⟩

theorem before_read (p : reading v u x (turn s n) e)
    (earlier : m ≤ n) : ∃ y, deposits v u x.1.1 (turn s m) y ∧ G.Cause y e := by
  obtain ⟨q,asked,afterWait⟩ := awoke v u p
  obtain ⟨y,_,packet,_,past⟩ := delivered v u asked earlier
  obtain ⟨_,_,read⟩ := load_event v u p
  exact ⟨y,packet.bytes,past e afterWait (by rw [Exec.proxy,read])⟩

theorem pair_order (p : reading v u x (turn s n) e)
    (w : deposits v u x.1.1 (turn s m) f) : G.Cause f e ∨ G.Cause e f := by
  rcases le_or_gt m n with earlier | later
  · obtain ⟨a,ha,pre⟩ := before_read v u p earlier
    obtain rfl := v.index.inj (ha.2.trans w.2.symm)
    exact .inl pre
  obtain ⟨a,_,ha,_,post,_⟩ := before_refill v u p.1 later w
  obtain rfl := v.index.inj (ha.2.2.trans p.2.2.symm)
  exact .inr post

theorem source (p : reading v u x (turn s n) e) :
    ∃ d, deposits v u x.1.1 (turn s n) d ∧ ∀ l, G.In e l → G.rf d l e := by
  classical
  obtain ⟨d,current,before⟩ := before_read v u p le_rfl
  obtain ⟨_,_,read⟩ := load_event v u p
  obtain ⟨_,_,_,_,write⟩ := data_event v u current
  have reads : G.Reads e := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have writes : G.Writes d := by rw [Exec.Writes,Exec.acc?,write]; rfl
  have ne : d ≠ e := by rintro rfl; cases current.2.symm.trans p.2.2
  refine ⟨d,current,fun l => ?_⟩
  intro atE
  have atL : l ∈ dataBytes ℓ u x.1.1 (turn s n) := by rw [Exec.In,Exec.fp,read] at atE; exact atE
  have dl : G.In d l := by rw [Exec.In,Exec.fp,write]; exact atL
  refine Protocol.read_version (n:=n) v.admitted (fun m => deposits v u x.1.1 (turn s m))
    (fun wr init => by_age v u wr init atL) reads (by simp [Exec.IsInit,read])
    (by simp [Exec.IsNc,read]) atE writes (by simp [Exec.IsInit,write]) dl ne before
    (fun w => v.index.inj (w.2.trans current.2.symm)) ?_ ?_
  · intro a m w earlier _
    obtain ⟨_,y,_,hy,_,old⟩ := before_refill v u p.1 earlier current
    obtain rfl := v.index.inj (hy.2.trans w.2.symm)
    exact old
  intro a m w later
  obtain ⟨a,_,ha,_,post,_⟩ := before_refill v u p.1 later w
  obtain rfl := v.index.inj (ha.2.2.trans p.2.2.symm)
  exact post

end Lachesis.Gemm.CLC
