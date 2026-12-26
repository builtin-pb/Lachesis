import Proofs.Exist.WaveEnd
import Proofs.Exist.Stalls

/-!
# The first pending stage

Read the final values of the performed stages.
-/

namespace Lachesis.Exist

open Lachesis.Real
open Realizable (byRank)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

namespace Prefix

variable {p : Prefix P} {t : Th} {e : Node p.rs} {stop : Th → Nat × Nat} {M : Mem L}

/-- The same observed footprint and value as in the scan, at every
coherence-last write to a location of this read. -/
private theorem last
    (snap : Snapshot (p.part stop) (p.rank ∘ Subtype.val) (fun _ => True) M)
    (hr : p.full.Reads e) {v : Val} (read : Mem.Read P.space M (p.full.fp e) v) :
    let H := p.part stop
    H.Returns (fun w l => p.full.In e l ∧ H.Writes w ∧ H.In w l ∧
      ∀ z, H.Writes z → H.In z l → ¬H.co w z) (p.full.fp e) v := by
  let H := p.part stop
  let src := fun w l => p.full.In e l ∧ H.Writes w ∧ H.In w l ∧
      ∀ z, H.Writes z → H.In z l → ¬H.co w z
  have last (l) (hl : p.full.In e l) : ∃ w, src w l := by
    obtain ⟨z,_,hz,hzl,_,top⟩ := snap l
    refine ⟨z,hl,hz,hzl,fun y hy hyl hco => ?_⟩
    rcases top y trivial hy hyl with rfl | lt
    · exact (lt_irrefl _ hco.2.2.2)
    · exact lt.asymm hco.2.2.2
  refine read (p.width hr) ?_ _ _ rfl ?_ last
  · intro l _
    obtain ⟨z,_,hz,_,he,_⟩ := snap l
    rw [← he]
    have hs := (same_of_rename (p.performs stop).1 z).writes
    rw [← (same_of_rename (p.performs stop).1 z).fp]
    exact p.proper (hs.mpr hz)
  · rintro y l ⟨hl,hy,hyl,top⟩
    obtain ⟨z,_,hz,hzl,he,above⟩ := snap l
    rcases above y trivial hy hyl with rfl | lt
    · exact ⟨hl,he⟩
    · exact (top z hz hzl ⟨hy,hz,⟨l,hyl,hzl⟩,lt⟩).elim

private theorem thread_map {E : Type} (op : Op Empty .thread) (v : Val) :
    let x := op.mapR (Empty.elim : Empty → E)
    x.blocks = op.blocks ∧ (x.withVal v).answers = (op.withVal v).answers := by
  cases op with
  | read _ u _ => cases u <;> exact ⟨rfl,rfl⟩
  | rmw _ _ b _ =>
    cases b with
    | none => exact ⟨rfl,rfl⟩
    | some u => cases u <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

private theorem block_reads (h : p.full.blocks e) : p.full.Reads e := by
  unfold Exec.Reads
  unfold Exec.blocks at h
  cases hx : p.full.acc? e with
  | none => simp_all
  | some a =>
    obtain ⟨_,op⟩ := a
    cases op <;> simp_all [Op.reads,Op.blocks]

theorem blocked (snap : Snapshot (p.part stop) (p.rank ∘ Subtype.val) (fun _ => True) M)
    {r : StepOut L} (hr : (p.rs t)[(stop t).1]? = some r)
    (h : Stalled P.space M r (stop t).2) : p.Blocked stop t := by
  obtain ⟨a,v,hb,blk,ne,read,fail⟩ := h
  have hx : ownAt p.rs t (stop t).1 (stop t).2 0 = some (.acc a) := by simp [ownAt,hr,hb]
  have hg : Good p.rs (.own t (stop t).1 (stop t).2 0) := Option.isSome_iff_exists.mpr ⟨_,hx⟩
  let e : Node p.rs := ⟨_,hg⟩
  have hev : p.full.ev e = .own t (t,(stop t).1) (stop t).2 (.acc a) := Real.ev_own hg hx
  have b : p.full.blocks e := by
    rw [Exec.blocks,Exec.acc?,hev]
    exact (thread_map (E := Node p.rs) a.op .leftover).1.trans blk
  have hf : p.full.fp e = a.fp := by rw [Exec.fp,hev]; rfl
  refine ⟨⟨e,rfl,b,by rw [hf]; exact ne,v,last snap (block_reads b) (by rw [hf]; exact read),?_⟩,?_⟩
  · rw [Exec.acc?,hev]
    exact congrArg some ((thread_map (E := Node p.rs) a.op v).2.trans fail)
  · intro j hj
    change (ownAt p.rs t (stop t).1 (stop t).2 j).isSome at hj
    cases j with
    | zero => rfl
    | succ j => simp [ownAt,hr,hb] at hj

end Prefix

namespace Wave

variable {a : Cut P} (w : Wave a)

/-- A wave whose every thread waits, each judged in the memory at the end, while every other thread has exited. -/
structure Stalls : Prop where
  scan : Scan P.space a.memory (Timeline.events w.xs)
  nonempty : w.group.Nonempty
  all : ∀ t ∈ w.group, Stalled P.space w.finalMem (w.recOf t) (w.stop t).2
  out : ∀ t ∉ w.group, Exited (P.env t) (a.s t)

theorem Stalls.joint (stalls : w.Stalls) : Joint a w.extended w.stop := by
  obtain ⟨scan,nonempty,all,out⟩ := stalls
  obtain ⟨ok,snap⟩ := w.part_answers scan
  obtain ⟨t,ht⟩ := nonempty
  have block (u) (hu : u ∈ w.group) : w.extended.Blocked w.stop u :=
    Prefix.blocked snap (w.next hu) (all u hu)
  refine ⟨w.prefixes,fun _ => rfl,?_,w.longer ⟨t,ht⟩,ok,⟨t,block _ ht⟩,fun u => ?_⟩
  · intro u
    change (w.rs u).length ≤ _
    unfold rs
    split <;> simp
  · by_cases hu : u ∈ w.group
    · exact .inl (block u hu)
    · right
      change (a.rs u).length = (w.rs u).length ∧ Exited _ (w.state u)
      rw [rs,state,ite_eq_right hu,ite_eq_right hu]
      exact ⟨rfl,out u hu⟩

end Wave

/-- A cut from which the live threads can only stop together. -/
def Stuck (a : Cut P) : Prop := ∃ w : Wave a, w.Stalls

end Lachesis.Exist
