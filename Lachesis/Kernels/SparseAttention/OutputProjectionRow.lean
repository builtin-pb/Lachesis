import Kernels.SparseAttention.OutputProjectionLoop

/-! # The six possible writes of one softmax lane -/

namespace Lachesis.SparseAttention.Output
open Front Lachesis.SparseAttention.Tree Box

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree} {ls : List (List Loc)}
    {r p I s j a : Nat} {live : Bool}

inductive Port
  | maximum | lse | send (batch : Nat)
  deriving DecidableEq

def Port.bytes (t : Thread k) (r : Nat) : Port → List Loc
  | .maximum => (wordsAt k (Arr.mx.addr k + 4*(64*r+t.2.val)) 4 1).flatten
  | .lse => (wordsAt k (Arr.lse.addr k + 4*(64*r+t.2.val)) 4 1).flatten
  | .send j => Head.out.host k r (strip (wp t) j)

def bulkPorts (t : Thread k) (js : List Nat) : List Port :=
  if wp t < 2 ∧ elected t then js.map Port.send else []

def ports (t : Thread k) : List Port :=
  (if t.2.val < 64 then [Port.maximum,.lse] else []) ++ bulkPorts t (List.range 4)

def rowBytes (t : Thread k) (r : Nat) := (ports t).map (Port.bytes t r)

namespace Projects

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option pp.maxSteps 150

local macro "silentNode" : tactic =>
  `(tactic| (refine quiet ?_ (fun _ _ => ?_); · intro m u v r h; cases h; rfl))

theorem batch (rest : Projects q ls) : Projects (oBatch t r s j live a q)
    (((bulkPorts t [j]).map (Port.bytes t r)) ++ ls) := by
  have sent : Projects (oSend t r s j q) (((bulkPorts t [j]).map (Port.bytes t r)) ++ ls) := by
    unfold oSend bulkPorts
    by_cases h : wp t < 2
    · rw [ite_eq_left h]
      refine meet fun _ _ => ?_
      by_cases yes : elected t
      · rw [ite_eq_left yes,ite_eq_left (And.intro h yes)]
        refine write ?_ (fun _ _ => rest)
        rintro _ _ _ _ rfl
        rfl
      · rw [ite_eq_right yes,ite_eq_right (fun u => yes u.2)]
        exact rest
    · rw [ite_eq_right h,ite_eq_right (fun u => h u.1)]
      exact rest
  have done : ∀ a f, Projects (oWrite t s j a f (oBarrier t j (oSend t r s j q)))
      (((bulkPorts t [j]).map (Port.bytes t r)) ++ ls) := by
    intro a f
    unfold oWrite
    apply fold
    · intro u _ go
      refine quiet ?_ (fun _ _ => go)
      rintro _ _ _ _ ⟨_,_,rfl⟩
      rfl
    · unfold oBarrier
      silentNode
      split
      · silentNode
        exact meet fun _ _ => sent
      · exact meet fun _ _ => sent
  unfold oBatch
  split
  · silentNode
    exact meet fun _ _ => done _ _
  · exact done _ _

theorem batches (rest : Projects q ls) (js : List Nat) :
    Projects (js.foldr (fun j => oBatch t r s j live a) q)
      (((bulkPorts t js).map (Port.bytes t r)) ++ ls) := by
  induction js with
  | nil => simpa [bulkPorts] using rest
  | cons j js ih =>
    have eq : bulkPorts t (j::js) = bulkPorts t [j] ++ bulkPorts t js := by
      unfold bulkPorts; split <;> simp
    rw [List.foldr_cons,eq,List.map_append,List.append_assoc]
    exact batch ih

theorem words (H : Setup k d) (hr : r < rows k) (ht : t.2.val < 64)
    {which : Arr} (size : which.size k = rows k * 256) {v : Nat} (rest : Projects q ls) :
    let offs := wordsAt k (which.addr k + 4*(64*r+t.2.val)) 4 1
    Projects (store 4 offs [v] q) (offs.flatten :: ls) := by
  refine write ?_ (fun _ _ => rest)
  rintro _ _ _ _ rfl
  have h := buffer H (H.host.buffers which) (a := which.addr k + 4*(64*r+t.2.val)) (by omega)
  obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte h
  change footprint ⟨[[.acc ⟨hostAt k (which.addr k + 4*(64*r+t.2.val)) :: _,.write .weak _⟩]],[]⟩ =
    some (hostAt k (which.addr k + 4*(64*r+t.2.val)) :: _)
  rw [eq]
  rfl

theorem row (H : Setup k d) (hr : r < rows k) (rest : Projects q ls) :
    Projects (softRow t r p I q) (rowBytes t r ++ ls) := by
  have out (live : Bool) (a : Nat) :
      Projects (Tree.output t r (I+tiles k r-1) live a q)
        (((bulkPorts t (List.range 4)).map (Port.bytes t r)) ++ ls) := by
    iterate 3 silentNode
    apply batches
    silentNode
    exact rest
  have recip (shift u : Nat) : Projects (softReciprocal t shift u
      (fun live a => Tree.output t r (I+tiles k r-1) live a q))
      (((bulkPorts t (List.range 4)).map (Port.bytes t r)) ++ ls) := by
    silentNode
    refine remembered fun _ => ?_
    exact meet fun _ _ => out _ _
  unfold rowBytes ports
  rw [List.map_append,List.append_assoc]
  unfold softRow
  iterate 4 silentNode
  apply loop
  intro x y z
  unfold softFinish
  iterate 2 silentNode
  refine meet fun _ _ => ?_
  silentNode
  refine remembered fun _ => ?_
  silentNode
  dsimp only
  by_cases ht : t.2.val < 64
  · rw [ite_eq_left ht,ite_eq_left ht]
    refine remembered fun _ => ?_
    dsimp only [softStats,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    refine remembered fun _ => ?_
    silentNode
    apply words (which := .mx) H hr ht rfl
    silentNode
    exact words (which := .lse) H hr ht rfl (recip _ _)
  · rw [ite_eq_right ht,ite_eq_right ht]
    exact recip _ _

end Projects
end Lachesis.SparseAttention.Output
