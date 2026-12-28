import Kernels.MoeDispatch.Combine.Rank
import Kernels.MoeDispatch.Combine.Output

/-! # The second warp compacts the map, all warps wait -/

namespace Lachesis.Dispatch.Combine
open Front Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {i j r u : Nat} {a : Routes} {v : Told}

def countStart (i u : Nat) := afterIndex u i + 3

def publishStart (i u : Nat) := countDone (countStart i u) u + 2

def endWarp (i u : Nat) (a : Routes) := publishStart i u + (if a.active u then 20 else 0)

noncomputable def gather (t : S.Thread) (C : Calls)
    (j r u i : Nat) (a : Routes) (v : Told) : Actions :=
  fetchIndex (S:=S) t.1 C r t.2.1.val u i a ++
  voteAt (S:=S) t u (afterIndex u i) a v ++
  publishCount t.1.val t.2.1.val u (countStart i u) v ++
  (if a.active u then sourceEvents (S:=S) t.1 C j r t.2.1.val u (publishStart i u) a v else [])

def mergeAt (i u : Nat) (a : Routes) :=
  if u/32 = 1 then endWarp (i+1) (u%32) a else i+1

def rowMeet (u : Nat) : Nat := if u/32 = 1 then 1 else 0

noncomputable def compaction (t : S.Thread) (C : Calls)
    (j r u i : Nat) (a : Routes) (v w : Told) : Actions :=
  (if u/32 = 1 then gather (S:=S) t C j r (u%32) (i+1) a v else []) ++
  [(mergeAt i u a + 3,barrier (S:=S) t (rowMeet u) Site.combineRows w)]

variable (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (meet : AllowsMeet allow)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hx : t.2.1.val < C.rows j r) (ha : a.Valid (C.slots j))

include H h ok meet hc hr hj hx ha

set_option maxRecDepth 7500
set_option maxHeartbeats 1200000

private theorem warp (hu : u < 32)
    (hm : Maps (Follows (S:=S) t.1 allow) t.1.val C.capacity r t.2.1.val u a)
    (p : T.Walk i i 59 0 (selected t.2.1.val (32+u) (C.tensor j r 6)) []) :
    ∃ v, T.Walk i (endWarp i u a) 99 1 (preserved t.2.1.val (32+u) (C.tensor j r 6))
      (gather (S:=S) t C j r u i a v) := by
  have size := (H.contract.valid.step j (hj ▸ H.contract.bound t.1)).2.1.trans H.contract.valid.room
  have p := read_index H h ok hc hr hj hx hu ha hm p
  obtain ⟨v,q⟩ := ballot_mask h meet ha size p.resume
  have f := write_count H h hc hu q.resume
  have g := branch_active h ha size f.resume
  have pre := ((p.join q).join f).join g
  refine ⟨v,?_⟩
  by_cases live : a.active u
  · rw [ite_eq_left live] at pre
    have a := write_source H h ok hc hr hj hx ha hm live pre.resume
    simp only [endWarp,gather,live,↓reduceIte]
    simpa only [List.append_nil,publishStart,countStart] using pre.join a
  · rw [ite_eq_right live] at pre
    simp only [endWarp,gather,live]
    exact pre.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem compact
    (hm : Maps (Follows (S:=S) t.1 allow) t.1.val C.capacity r t.2.1.val (u%32) a)
    (p : T.Walk i i 58 0 (selected t.2.1.val u (C.tensor j r 6)) []) :
    ∃ v w, T.Walk i (mergeAt i u a + 4) 103 (rowMeet u + 1)
      (atCount (output C j r t.2.1.val) u) (compaction (S:=S) t C j r u i a v w) := by
  have p := p.branch (w:=ind (u/32 ≠ 1)) h rfl rfl rfl
  have branch : ∃ v, T.Walk i (mergeAt i u a) 99 (rowMeet u)
      (preserved t.2.1.val u (C.tensor j r 6))
      (if u/32 = 1 then gather (S:=S) t C j r (u%32) (i+1) a v else []) := by
    by_cases lane : u/32 = 1
    · rw [ite_eq_left (ind_zero (not_not.mpr lane))] at p
      have ix : 32 + u%32 = u := by omega
      obtain ⟨v,q⟩ := warp (i:=i+1) H h ok meet hc hr hj hx ha (Nat.mod_lt u (by decide)) hm
        (by rw [ix]; exact p.resume)
      rw [ix] at q
      refine ⟨v,?_⟩
      simp only [mergeAt,rowMeet,lane,↓reduceIte]
      exact p.join q
    · rw [ite_eq_right (ind_ne.mpr lane)] at p
      refine ⟨.all,?_⟩
      simp only [mergeAt,rowMeet,lane,↓reduceIte]
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  obtain ⟨v,p⟩ := branch
  have q := advance_output H h hc hr hj hx p.resume
  obtain ⟨w,q⟩ := q.barSync h rfl rfl meet
  refine ⟨v,w,?_⟩
  simpa only [List.nil_append,compaction] using p.join q

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.compact
