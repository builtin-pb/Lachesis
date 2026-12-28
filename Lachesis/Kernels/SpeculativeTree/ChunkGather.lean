import Kernels.SpeculativeTree.ChunkSweep
import Kernels.SpeculativeTree.ChunkShared

/-! # The three sequences of shared reads and lane-zero operations

The full gather trace retains the replies. Even if a load was supplied
a nonnumeric value, the track has a continuation and its events are
known. Only the arithmetic conclusion needs the numeric replies. -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

private theorem word {op : AluOp} {a b j : Nat} {u : Told} {c : Pick}
    (h : op.gives [a,reply u c j] b) :
    ∀ z, u.own j = .num z → op.gives [a,z%2^32] b := by
  intro z hz
  rw [reply,hz] at h
  exact h

set_option maxHeartbeats 800000 in
private theorem gather (bar : Told) {op : AluOp}
    {u0 u1 u2 u3 u4 u5 u6 u7 u8 : Told}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 : Pick}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : Nat}
    (e1 : op.gives [a0,reply u0 c0 0] a1)
    (e2 : op.gives [a1,reply u1 c1 0] a2)
    (e3 : op.gives [a2,reply u1 c1 1] a3)
    (e4 : op.gives [a3,reply u2 c2 0] a4)
    (e5 : op.gives [a4,reply u2 c2 1] a5)
    (e6 : op.gives [a5,reply u2 c2 2] a6)
    (e7 : op.gives [a6,reply u2 c2 3] a7)
    (e8 : op.gives [a7,reply u3 c3 0] a8)
    (e9 : op.gives [a8,reply u3 c3 1] a9)
    (e10 : op.gives [a9,reply u3 c3 2] a10)
    (e11 : op.gives [a10,reply u3 c3 3] a11)
    (e12 : op.gives [a11,reply u4 c4 0] a12)
    (e13 : op.gives [a12,reply u4 c4 1] a13)
    (e14 : op.gives [a13,reply u4 c4 2] a14)
    (e15 : op.gives [a14,reply u4 c4 3] a15)
    (e16 : op.gives [a15,reply u5 c5 0] a16)
    (e17 : op.gives [a16,reply u5 c5 1] a17)
    (e18 : op.gives [a17,reply u5 c5 2] a18)
    (e19 : op.gives [a18,reply u5 c5 3] a19)
    (e20 : op.gives [a19,reply u6 c6 0] a20)
    (e21 : op.gives [a20,reply u6 c6 1] a21)
    (e22 : op.gives [a21,reply u6 c6 2] a22)
    (e23 : op.gives [a22,reply u6 c6 3] a23)
    (e24 : op.gives [a23,reply u7 c7 0] a24)
    (e25 : op.gives [a24,reply u7 c7 1] a25)
    (e26 : op.gives [a25,reply u7 c7 2] a26)
    (e27 : op.gives [a26,reply u7 c7 3] a27)
    (e28 : op.gives [a27,reply u8 c8 0] a28)
    (e29 : op.gives [a28,reply u8 c8 1] a29)
    (e30 : op.gives [a29,reply u8 c8 2] a30)
    (e31 : op.gives [a30,reply u8 c8 3] a31) :
    Gather.Fits ⟨bar,
      fun i => [u0,u1,u2,u3,u4,u5,u6,u7,u8].getD i .all,
      fun i => [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31].getD i 0⟩ op a0 := by
  refine ⟨rfl,?_⟩
  intro i hi
  interval_cases i
  · exact word e1
  · exact word e2
  · exact word e3
  · exact word e4
  · exact word e5
  · exact word e6
  · exact word e7
  · exact word e8
  · exact word e9
  · exact word e10
  · exact word e11
  · exact word e12
  · exact word e13
  · exact word e14
  · exact word e15
  · exact word e16
  · exact word e17
  · exact word e18
  · exact word e19
  · exact word e20
  · exact word e21
  · exact word e22
  · exact word e23
  · exact word e24
  · exact word e25
  · exact word e26
  · exact word e27
  · exact word e28
  · exact word e29
  · exact word e30
  · exact word e31

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
  {T : LaneTrack (calls (t.1.val/3)) t} {i j a b v : Nat} {rs : List (Nat × Record)}

def before1 (x : Batch) (t : S.Thread) : Regs :=
  [(77,t.2.2.val%32),(104,1024+4*(t.2.2.val/32))] ++ copied x t

def before3 (x : Batch) (t : S.Thread) (a b : Nat) : Regs :=
  [(99,a),(192,b)] ++ location x t

def fetchedAll (t : S.Thread) (j : Nat) (d : Gather) : List (Nat × Record) :=
  (List.range 9).map fun g => (j+(g+firstWord g-1),fetched (S:=S) t g (d.read g))

local macro "collect_ " H:ident ht:ident p:ident h:ident v:ident bar:ident : tactic => `(tactic| (
  have q := ($p).resume
  obtain ⟨u0,c0,q⟩ := q.read1 $h rfl rfl rfl (shared_load $H $ht (g:=0) (by decide))
  obtain ⟨a1,e1,q⟩ := q.float (ns:=[$v,reply u0 c0 0]) $h rfl rfl rfl rfl rfl
  obtain ⟨u1,c1,q⟩ := q.read2 $h rfl rfl rfl (shared_load $H $ht (g:=1) (by decide))
  obtain ⟨a2,e2,q⟩ := q.float (ns:=[a1,reply u1 c1 0]) $h rfl rfl rfl rfl rfl
  obtain ⟨a3,e3,q⟩ := q.float (ns:=[a2,reply u1 c1 1]) $h rfl rfl rfl rfl rfl
  obtain ⟨u2,c2,q⟩ := q.read4 $h rfl rfl rfl (shared_load $H $ht (g:=2) (by decide))
  obtain ⟨a4,e4,q⟩ := q.float (ns:=[a3,reply u2 c2 0]) $h rfl rfl rfl rfl rfl
  obtain ⟨a5,e5,q⟩ := q.float (ns:=[a4,reply u2 c2 1]) $h rfl rfl rfl rfl rfl
  obtain ⟨a6,e6,q⟩ := q.float (ns:=[a5,reply u2 c2 2]) $h rfl rfl rfl rfl rfl
  obtain ⟨a7,e7,q⟩ := q.float (ns:=[a6,reply u2 c2 3]) $h rfl rfl rfl rfl rfl
  obtain ⟨u3,c3,q⟩ := q.read4 $h rfl rfl rfl (shared_load $H $ht (g:=3) (by decide))
  obtain ⟨a8,e8,q⟩ := q.float (ns:=[a7,reply u3 c3 0]) $h rfl rfl rfl rfl rfl
  obtain ⟨a9,e9,q⟩ := q.float (ns:=[a8,reply u3 c3 1]) $h rfl rfl rfl rfl rfl
  obtain ⟨a10,e10,q⟩ := q.float (ns:=[a9,reply u3 c3 2]) $h rfl rfl rfl rfl rfl
  obtain ⟨a11,e11,q⟩ := q.float (ns:=[a10,reply u3 c3 3]) $h rfl rfl rfl rfl rfl
  obtain ⟨u4,c4,q⟩ := q.read4 $h rfl rfl rfl (shared_load $H $ht (g:=4) (by decide))
  obtain ⟨a12,e12,q⟩ := q.float (ns:=[a11,reply u4 c4 0]) $h rfl rfl rfl rfl rfl
  obtain ⟨a13,e13,q⟩ := q.float (ns:=[a12,reply u4 c4 1]) $h rfl rfl rfl rfl rfl
  obtain ⟨a14,e14,q⟩ := q.float (ns:=[a13,reply u4 c4 2]) $h rfl rfl rfl rfl rfl
  obtain ⟨a15,e15,q⟩ := q.float (ns:=[a14,reply u4 c4 3]) $h rfl rfl rfl rfl rfl
  obtain ⟨u5,c5,q⟩ := q.read4 $h rfl rfl rfl (shared_load $H $ht (g:=5) (by decide))
  obtain ⟨a16,e16,q⟩ := q.float (ns:=[a15,reply u5 c5 0]) $h rfl rfl rfl rfl rfl
  obtain ⟨a17,e17,q⟩ := q.float (ns:=[a16,reply u5 c5 1]) $h rfl rfl rfl rfl rfl
  obtain ⟨a18,e18,q⟩ := q.float (ns:=[a17,reply u5 c5 2]) $h rfl rfl rfl rfl rfl
  obtain ⟨a19,e19,q⟩ := q.float (ns:=[a18,reply u5 c5 3]) $h rfl rfl rfl rfl rfl
  obtain ⟨u6,c6,q⟩ := q.read4 $h rfl rfl rfl (shared_load $H $ht (g:=6) (by decide))
  obtain ⟨a20,e20,q⟩ := q.float (ns:=[a19,reply u6 c6 0]) $h rfl rfl rfl rfl rfl
  obtain ⟨a21,e21,q⟩ := q.float (ns:=[a20,reply u6 c6 1]) $h rfl rfl rfl rfl rfl
  obtain ⟨a22,e22,q⟩ := q.float (ns:=[a21,reply u6 c6 2]) $h rfl rfl rfl rfl rfl
  obtain ⟨a23,e23,q⟩ := q.float (ns:=[a22,reply u6 c6 3]) $h rfl rfl rfl rfl rfl
  obtain ⟨u7,c7,q⟩ := q.read4 $h rfl rfl rfl (shared_load $H $ht (g:=7) (by decide))
  obtain ⟨a24,e24,q⟩ := q.float (ns:=[a23,reply u7 c7 0]) $h rfl rfl rfl rfl rfl
  obtain ⟨a25,e25,q⟩ := q.float (ns:=[a24,reply u7 c7 1]) $h rfl rfl rfl rfl rfl
  obtain ⟨a26,e26,q⟩ := q.float (ns:=[a25,reply u7 c7 2]) $h rfl rfl rfl rfl rfl
  obtain ⟨a27,e27,q⟩ := q.float (ns:=[a26,reply u7 c7 3]) $h rfl rfl rfl rfl rfl
  obtain ⟨u8,c8,q⟩ := q.read4 $h rfl rfl rfl (shared_load $H $ht (g:=8) (by decide))
  obtain ⟨a28,e28,q⟩ := q.float (ns:=[a27,reply u8 c8 0]) $h rfl rfl rfl rfl rfl
  obtain ⟨a29,e29,q⟩ := q.float (ns:=[a28,reply u8 c8 1]) $h rfl rfl rfl rfl rfl
  obtain ⟨a30,e30,q⟩ := q.float (ns:=[a29,reply u8 c8 2]) $h rfl rfl rfl rfl rfl
  obtain ⟨a31,e31,q⟩ := q.float (ns:=[a30,reply u8 c8 3]) $h rfl rfl rfl rfl rfl
  refine ⟨_,?_,gather $bar e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31,($p).join (q.keep _ ?_)⟩
  · rfl))

include H ht

set_option maxHeartbeats 1800000 in
theorem readFirst (p : T.Walk i j 110 6 ((99,v)::before1 (calls (t.1.val/3)) t) rs)
    (bar : Told) :
    ∃ d : Gather, d.bar = bar ∧ d.Fits add v ∧
      T.Walk i (j+40) 150 6 ((99,d.acc 31)::before1 (calls (t.1.val/3)) t)
        (rs ++ fetchedAll t j d) := by
  have h := H.chunk_text (t:=t) ht
  collect_ H ht p h v bar
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 1800000 in
theorem readSecond (p : T.Walk i j 182 13 ((192,v)::before2 (calls (t.1.val/3)) t a) rs)
    (bar : Told) :
    ∃ d : Gather, d.bar = bar ∧ d.Fits add v ∧
      T.Walk i (j+40) 222 13 ((192,d.acc 31)::before2 (calls (t.1.val/3)) t a)
        (rs ++ fetchedAll t j d) := by
  have h := H.chunk_text (t:=t) ht
  collect_ H ht p h v bar
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 1800000 in
theorem readThird (p : T.Walk i j 234 16 ((260,v)::before3 (calls (t.1.val/3)) t a b) rs)
    (bar : Told) :
    ∃ d : Gather, d.bar = bar ∧ d.Fits (.max 32 true) v ∧
      T.Walk i (j+40) 274 16 ((260,d.acc 31)::before3 (calls (t.1.val/3)) t a b)
        (rs ++ fetchedAll t j d) := by
  have h := H.chunk_text (t:=t) ht
  collect_ H ht p h v bar
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Chunk
