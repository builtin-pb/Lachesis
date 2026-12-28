import Kernels.SpeculativeTree.ChunkPublish
import Kernels.SpeculativeTree.ChunkGather

/-! # Thread zero reads the shared memory and keeps the result -/

namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
  {T : LaneTrack (calls (t.1.val/3)) t} {i j m pc a b v : Nat}
  {regs : Regs} {rs : List (Nat × Record)}

def collected (t : S.Thread) (j : Nat) (d : Gather) : List (Nat × Record) :=
  if t.2.2.val = 0 then fetchedAll t j d else []

include H ht

private theorem reader (p : T.Walk i j pc m regs rs)
    (bar : Told) {flag dst : Nat} {rest : Regs} {op : AluOp}
    (hp : Nat.blt pc 293 = true)
    (hc : chunkText.line pc = (some (flag,true),.bra (pc+41)))
    (hf : regs.lookup flag = some (ind (t.2.2.val ≠ 0)))
    (hk : Keeps regs ((dst,v)::rest))
    (go : T.Walk i (j+1) (pc+1) m ((dst,v)::rest) rs →
      ∃ d : Gather, d.bar = bar ∧ d.Fits op v ∧
        T.Walk i (j+1+40) (pc+41) m ((dst,d.acc 31)::rest) (rs ++ fetchedAll t (j+1) d)) :
    ∃ d : Gather, d.bar = bar ∧ (t.2.2.val = 0 → d.Fits op v) ∧
      T.Walk i (j+1+readerCost t.2.2.val) (pc+41) m ((dst,d.acc 31)::rest)
        (rs ++ collected t (j+1) d) := by
  have q := (p.branch (H.chunk_text ht) hp hc hf).keep _ hk
  simp only [ind_eq,not_not] at q
  by_cases he : t.2.2.val = 0
  · rw [ite_eq_left he] at q
    obtain ⟨d,hd,fit,w⟩ := go q
    refine ⟨d,hd,fun _ => fit,?_⟩
    simp only [readerCost,collected,ite_eq_left he]
    exact w
  · rw [ite_eq_right he] at q
    refine ⟨⟨bar,fun _ => .all,fun _ => v⟩,rfl,fun h => (he h).elim,?_⟩
    simp only [readerCost,collected,ite_eq_right he,List.append_nil]
    exact q

theorem first_plane (p : T.Walk i j 100 5
    ((99,v)::(77,t.2.2.val%32)::copied (calls (t.1.val/3)) t) rs) :
    let x := calls (t.1.val/3)
    let k := j+6+leaderCost t.2.2.val
    ∃ d : Gather, (t.2.2.val = 0 → d.Fits add v) ∧
      T.Walk i (k+3+readerCost t.2.2.val) 150 6 ((99,d.acc 31)::before1 x t)
        (rs ++ publish t (j+6) v ++ [(k,Dispatch.barrier (S:=S) t 5 107 d.bar)] ++
          collected t (k+3) d) := by
  intro x k
  let u := t.2.2.val
  have hu : u < 1024 := ((H.thread_lt t).2.1 ht).2
  have h := H.chunk_text (t:=t) ht
  have q := p.alu (ns:=[u%32,0]) h rfl rfl rfl rfl rfl (nonzero (u:=u%32) (by omega))
  have q := q.alu (ns:=[u,3]) (w:=u/8) h rfl rfl rfl rfl rfl
    (by rw [a_shr_div (P:=8) rfl,Nat.mod_eq_of_lt (by omega)])
  have q := q.alu (ns:=[u/8,124]) h rfl rfl rfl rfl rfl (laneSlot hu)
  have q := q.alu (ns:=[1024]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[1024,4*(u/32)]) (w:=1024+4*(u/32)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt (by omega))
  have q := publish_word H ht q (v:=v) rfl rfl rfl rfl rfl rfl
  obtain ⟨bar,q⟩ := barrier q h rfl rfl
  have q := q.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (nonzero hu)
  obtain ⟨d,hd,fit,q⟩ := reader H ht q bar (v:=v) (dst:=99) (rest:=before1 x t) (op:=add)
    rfl rfl rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    (fun r => readFirst H ht r bar)
  subst bar
  exact ⟨d,fit,q⟩

theorem second_plane (p : T.Walk i j 150 6 ((99,a)::before1 (calls (t.1.val/3)) t) rs) :
    let x := calls (t.1.val/3)
    let k := j+28+leaderCost t.2.2.val
    ∃ (clear : Told) (s : Sweep) (d : Gather), s.Fits t.2.2.val (pair x t) ∧
      (t.2.2.val = 0 → d.Fits add (s.step 5)) ∧
      T.Walk i (k+3+readerCost t.2.2.val) 222 13 ((192,d.acc 31)::before2 x t a)
        (rs ++ ([(j+1,Dispatch.barrier (S:=S) t 6 151 clear)] ++ swept s t (j+8) 7 158) ++
          publish t (j+28) (s.step 5) ++ [(k+1,Dispatch.barrier (S:=S) t 12 180 d.bar)] ++
          collected t (k+3) d) := by
  intro x k
  let u := t.2.2.val
  have hu : u < 1024 := ((H.thread_lt t).2.1 ht).2
  have h := H.chunk_text (t:=t) ht
  have q := p.resume.alu (ns:=[u%32,0]) h rfl rfl rfl rfl rfl (nonzero (u:=u%32) (by omega))
  obtain ⟨clear,q⟩ := barrier q h rfl rfl
  obtain ⟨s,fit,q⟩ := second_sweep q h
  have q := publish_word H ht (p.join q) (v:=s.step 5) rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (nonzero hu)
  obtain ⟨bar,q⟩ := barrier q h rfl rfl
  obtain ⟨d,hd,ok,q⟩ := reader H ht q bar (v:=s.step 5) (dst:=192) (rest:=before2 x t a) (op:=add)
    rfl rfl rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    (fun r => readSecond H ht r bar)
  subst bar
  exact ⟨clear,s,d,fit,ok,q⟩

def high (x : Batch) (t : S.Thread) := localMax (weights x (batch x t)) (off x t)

theorem third_plane (p : T.Walk i j 222 13 ((192,b)::before2 (calls (t.1.val/3)) t a) rs) :
    let x := calls (t.1.val/3)
    let k := j+8+leaderCost t.2.2.val
    ∃ (clear table : Told) (d : Gather),
      (t.2.2.val = 0 → d.Fits (.max 32 true) (reduxOf (.max 32 true) (2^31) table.ins)) ∧
      T.Walk i (k+3+readerCost t.2.2.val) 274 16 ((260,d.acc 31)::before3 x t a b)
        (rs ++ [(j+1,Dispatch.barrier (S:=S) t 13 223 clear),
          (j+6,Dispatch.ballot (S:=S) t 14 228 (high x t%2^32) table)] ++
          publish t (j+8) (reduxOf (.max 32 true) (2^31) table.ins) ++
          [(k+1,Dispatch.barrier (S:=S) t 15 232 d.bar)] ++ collected t (k+3) d) := by
  intro x k
  let u := t.2.2.val
  let r := weights x (batch x t)
  let z := off x t
  have hu : u < 1024 := ((H.thread_lt t).2.1 ht).2
  have h := H.chunk_text (t:=t) ht
  have q := p.resume.alu (ns:=[u%32,0]) h rfl rfl rfl rfl rfl (nonzero (u:=u%32) (by omega))
  obtain ⟨clear,q⟩ := barrier q h rfl rfl
  have q := q.alu (ns:=[key r z,key r (z+1)]) h rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[key r (z+2),key r (z+3)]) h rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[smax (key r z) (key r (z+1)),smax (key r (z+2)) (key r (z+3))])
    (w:=high x t) h rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[full]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨table,q⟩ := redux q h rfl rfl (v:=high x t) rfl rfl
  let w := reduxOf (.max 32 true) (2^31) table.ins
  have q := publish_word H ht (p.join q) (v:=w) rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (nonzero hu)
  obtain ⟨bar,q⟩ := barrier q h rfl rfl
  obtain ⟨d,hd,ok,q⟩ := reader H ht q bar (v:=w) (dst:=260) (rest:=before3 x t a b)
    (op:=.max 32 true) rfl rfl rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    (fun r => readThird H ht r bar)
  subst bar
  exact ⟨clear,table,d,ok,q⟩

end Lachesis.SpeculativeTree.Chunk
