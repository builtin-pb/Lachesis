import Kernels.SparseAttention.GuideSoft

/-! # All four output batches take their load decision from the same vote -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC Output

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {m p r i j a w c o s : Nat} {q : Tree} {cs : List Call}
    {xs : Nat → Nat} {live : Bool}

def sendCalls (w j : Nat) : List Call :=
  if w < 2 then [.fixed (electPC j) 0] else []

def batchCalls (w j : Nat) (live : Bool) : List Call :=
  (if live then [.fixed (loadPC j) (2097152*w+64*j),.fixed (loadPC j+1) 0] else []) ++
    [.fixed (syncPC j) Bar.all.id.val] ++ sendCalls w j

theorem Ready.send (more : H.Ready t (m+(sendCalls (wp t) j).length) p cs q) :
    H.Ready t m p (sendCalls (wp t) j ++ cs) (Tree.oSend t r s j q) := by
  unfold sendCalls Tree.oSend at *
  split
  · rename_i h
    rw [if_pos h] at more
    apply elect
    split
    · exact record (fun _ => ⟨by simp [storeRec],rfl,rfl⟩) more
    · exact more
  · rename_i h
    rw [if_neg h] at more
    exact more

theorem Ready.outputBar (more : H.Ready t (m+1) p cs q) :
    H.Ready t m p (.fixed (syncPC j) Bar.all.id.val::cs) (Tree.oBarrier t j q) := by
  unfold Tree.oBarrier
  apply fence
  split
  · exact fence (bar (b := .all) more)
  · exact bar (b := .all) more

theorem Ready.chunk {xs : Nat → Nat} (more : H.Ready t m p cs q) :
    H.Ready t m p cs (.ask (Output.chunk c o a xs) fun _ _ => q) := by
  refine solo rfl ?_ (fun _ _ => trivial) (fun _ _ => more)
  intro x hx
  obtain ⟨_,_,e⟩ := hx.2.2.2
  rw [e]
  exact ⟨by simp,rfl,rfl⟩

theorem Ready.write (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.oWrite t s j a xs q) := by
  unfold Tree.oWrite
  generalize List.range 8 = us
  induction us with
  | nil => exact more
  | cons u us ih => exact chunk ih

theorem Ready.outBatch (more : H.Ready t (m+(batchCalls (wp t) j live).length) p cs q) :
    H.Ready t m p (batchCalls (wp t) j live ++ cs) (Tree.oBatch t r s j live a q) := by
  rw [batchCalls,List.append_assoc,List.append_assoc,List.cons_append,
    List.nil_append]
  rw [batchCalls,List.length_append,List.length_append,← Nat.add_assoc,← Nat.add_assoc] at more
  cases live <;> simp only [Tree.oBatch, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons,List.length_nil,Nat.add_zero] at more ⊢
  · refine write ?_
    refine outputBar ?_
    exact send more
  · refine transfer fun _ _ => tcWait ?_
    refine write ?_
    refine outputBar ?_
    exact send more

def batches (w : Nat) (live : Bool) (js : List Nat) :=
  js.flatMap fun j => batchCalls w j live

theorem Ready.batches {js : List Nat}
    (more : H.Ready t (m+(History.batches (wp t) live js).length) p cs q) :
    H.Ready t m p (History.batches (wp t) live js ++ cs)
      (js.foldr (fun j => Tree.oBatch t r s j live a) q) := by
  induction js generalizing m with
  | nil => exact more
  | cons j js ih =>
    rw [History.batches,List.flatMap_cons,List.append_assoc,List.foldr_cons]
    refine outBatch (ih ?_)
    rw [History.batches,List.flatMap_cons,List.length_append,← Nat.add_assoc] at more
    exact more

theorem Ready.output (more : H.Ready t
    (m+(History.batches (wp t) live (List.range 4)).length) p cs q) :
    H.Ready t m p (History.batches (wp t) live (List.range 4) ++ cs)
      (Tree.output t r i live a q) :=
  .wait (.fence (.fence (.batches (.record (fun _ => ⟨by simp,rfl,rfl⟩) more))))

theorem Ready.reciprocal {shift u : Nat} {next : Bool → Nat → Tree}
    (more : ∀ v, H.Ready t (m+1) p cs (next (H.ballot t.1 (wp t) m) v)) :
    H.Ready t m p (⟨1201,none⟩::cs) (Tree.softReciprocal t shift u next) :=
  .param (.remember fun _ => .vote (more _))

theorem Ready.finish {x y z : Nat} {next : Bool → Nat → Tree}
    (more : ∀ v, H.Ready t (m+2) p cs (next (H.ballot t.1 (wp t) (m+1)) v)) :
    H.Ready t m p (.fixed 1129 Bar.all.id.val::⟨1201,none⟩::cs)
      (Tree.softFinish t r p x y z next) := by
  refine wait (store (bar (b := .all) (read4 fun _ _ => remember fun f => param ?_)))
  by_cases hi : t.2.val < 64
  · rw [ite_eq_left hi]
    refine remember fun _ => ?_
    unfold Tree.softStats
    refine remember fun _ => param ?_
    refine store ?_
    exact param (store (reciprocal more))
  · rw [ite_eq_right hi]
    exact reciprocal more

end Lachesis.SparseAttention.History
