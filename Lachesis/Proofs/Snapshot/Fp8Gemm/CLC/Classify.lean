import Proofs.Snapshot.Fp8Gemm.CLC.Delivery
import Proofs.Snapshot.Fp8Gemm.Reader.Posts
import Proofs.Snapshot.Fp8Gemm.Prologue.Origin

/-! # From a write to a participant and turn -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x : Actor} {i j k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e : E} {w : Key}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

def classified (e : E) : Prop :=
  (∃ w, (ledger v u).Edit w e) ∨ ∃ r i, deposits v u r i e

theorem scheduled_write (wr : G.Writes e) (pos : (v.name e).record = some (S l,k))
    (le : i ≤ (B (manager l)).last)
    (how : (l.val < 4 ∧ k = begin v u l i+21) ∨ (l.val = 0 ∧ k = begin v u l i+26)) :
    classified v u e := by
  rcases how with ⟨small,rfl⟩ | ⟨zero,rfl⟩
  · let r : Fin 4 := ⟨l.val,small⟩
    have hr := List.getElem?_eq_getElem (v.index.record pos)
    obtain ⟨b,row⟩ := arm_row v u (r := r) le hr
    rw [row] at hr
    have atP := v.index.singleton pos hr
    left
    refine ⟨(.full r,cell i),i/2,.arm,arm v u ?_⟩
    rw [turn_index]
    exact ⟨le,atP⟩
  obtain rfl : l = 0 := Fin.ext zero
  obtain ⟨r,paid | paid⟩ := classify_sent v u wr le pos
  · exact .inr ⟨r,i,paid⟩
  left
  refine ⟨(.full r,cell i),i/2,.completion,signal v u ?_⟩
  rwa [turn_index]

theorem location_write (wr : G.Writes e) (pos : (v.name e).record = some (T x,k))
    (whereAt : Job.Posting (task x) x.2 (v.entry (T x)) (B x) k) :
    classified v u e := by
  obtain ⟨active,i,le,credit | ⟨sch,post⟩⟩ := whereAt
  · subst k
    have hx := reader_iff.mpr active
    have hr := List.getElem?_eq_getElem (v.index.record pos)
    obtain ⟨b,row⟩ := credit_row v u hx le hr
    rw [row] at hr
    have atP := v.index.singleton pos hr
    left
    refine ⟨(.returns,cell i),i/2,.reader x,paid v u ?_⟩
    rw [turn_index]
    exact ⟨hx,le,atP⟩
  obtain ⟨⟨r,w⟩,l⟩ := x
  have eq : ((r,w),l) = manager l := (scheduler_iff _).mp sch
  rw [eq] at le pos post
  exact scheduled_write v u wr pos le post

open Traffic

theorem classify_source {j home : Nat} (wr : G.Writes e) (point : G.In e (octet home j))
    (real : ¬G.IsInit e) (mem : schedulerByte j) :
    early v e ∨ ∃ base, classified v base e := by
  obtain ⟨t,k,out,pos,hr,hit⟩ := Touch.write v.index.atName wr point real
  have source := writers h (u := t.1) (t := t.2) (v.run t) (v.start t) hit hr
  rcases (v.log t).posts h hr hit mem source with ⟨off,lo,hi,al,pc⟩ | actor
  · refine .inl ⟨_,_,pos,?_⟩
    rw [pc]
    have : off = 208 ∨ off = 216 ∨ off = 224 ∨ off = 232 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  right
  suffices ∀ base, InCluster ℓ base t → classified v base e from ⟨t.1,this _ rfl⟩
  intro base same
  obtain ⟨x,rfl⟩ := place_covers h same
  rw [place_job,place_lane] at actor
  exact location_write v base wr pos actor

end Lachesis.Gemm.CLC
