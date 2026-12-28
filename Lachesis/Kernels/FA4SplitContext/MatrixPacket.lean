import Kernels.FA4SplitContext.MatrixWalk
import Kernels.FA4SplitContext.W15Results

/-! # Each W12 packet load has an earlier acquiring wait -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {e : Env Reg Location} {winner : Fin 32} {pc x i k j n b : Nat}

def Received (x : Nat) (es : List (Entry Location)) : Prop :=
  ∀ (j : Nat) (y : Entry Location), es[j]? = some y → y.pc = 2153 →
    ∃ i < j, es[i]? = some (observe 2152 (shared x 2368 8) false)

private theorem before_prod {u st : Nat} (bound : pc+12 ≤ 2153) :
    ∀ y ∈ products e winner pc x u st, y.pc < 2153 := by
  intro y mem
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp mem
  have := List.mem_range'.mp hj
  unfold only at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    change pc+j < 2153
    omega
  contradiction

private theorem before_visit : ∀ y ∈ visit e winner x i k n, y.pc < 2153 := by
  have round (j : Nat) : ∀ y ∈ rounds e winner x k j n, y.pc < 2153 := by
    induction n generalizing k j with
    | zero =>
      by_cases win : winner = e.lane <;>
        simp [rounds,lastPair,give,sums,only,win,exchange,Prepare.offered,observe,fenceAt,
          signal,sum,multiply]
    | succ n ih =>
      rw [rounds]
      refine List.forall_mem_append.mpr ⟨?_,ih (k:=k+1) (j+1)⟩
      by_cases win : winner = e.lane <;>
        simp only [lower,upper,give,sums,scores,only,win,↓reduceIte,List.forall_mem_append,
          List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,true_and,and_true] <;>
        simp only [exchange,Prepare.offered,observe,fenceAt,signal,sum,multiply, Nat.reduceAdd,
          Nat.reduceLT,true_and,and_true]
      all_goals exact ⟨before_prod (by decide),before_prod (by decide)⟩
  rw [visit]
  refine List.forall_mem_append.mpr ⟨?_,round 0⟩
  by_cases win : winner = e.lane <;>
    simp only [initialScores,nextScores,give,scores,only,win,↓reduceIte,List.forall_mem_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,true_and,and_true] <;>
    simp only [exchange,Prepare.offered,observe,fenceAt,signal,Nat.reduceAdd,Nat.reduceLT,true_and,and_true]
  all_goals exact ⟨before_prod (by decide),before_prod (by decide)⟩

private theorem before_entry : ∀ y ∈ opening c p t, y.pc ≠ 2153 := by
  unfold opening acquire scan inputs countRead fetch
  split_ifs <;>
    simp [arguments,prologue,Tile.rounds,Tile.start,Prepare.read,twins,exchange,Prepare.offered,
      Prepare.barrier,adjust,initFence,named,collective]

theorem received : Received t.2.1.val (working c p f t b) := by
  unfold working
  rw [List.append_assoc _ (pickup ..)]
  generalize h : opening c p t ++ choices (S.prog.env t) c (params t) b ++
      offsets c (words c p.ℓ) b ++ visit (S.prog.env t)
        (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)) t.2.1.val 0 0
        (iterations c t.2.1.val b) = es
  intro j y hy pc
  have late : es.length ≤ j := by
    by_contra! lt
    rw [List.getElem?_append_left lt] at hy
    have site := List.mem_of_getElem? hy
    rw [← h] at site
    simp only [List.mem_append] at site
    rcases site with ((op|sel)|key)|issue
    · exact before_entry _ op pc
    · have ok : ∀ y ∈ choices (S.prog.env t) c (params t) b, y.pc ≠ 2153 := by
        unfold choices prior
        split <;> simp [Prepare.read,exchange,Prepare.offered]
      exact ok _ sel pc
    · simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl <;> simp [Prepare.read] at pc
    exact (before_visit _ issue).ne pc
  have wait : (es ++ (pickup t.2.1.val c.batch 0 ++ close (S.prog.env t) t.2.1.val))[es.length]? =
      some (observe 2152 (shared t.2.1.val 2368 8) false) := by
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  refine ⟨es.length,lt_of_le_of_ne late ?_,wait⟩
  rintro rfl
  cases Option.some.inj (wait.symm.trans hy)
  simp [observe] at pc

variable {H : History c S p f a} (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)

include F D G in
theorem packet {K : W15.Table} {m : Nat} (ht : t.1.val = 1)
    (live : t.2.1.val < c.tickets c.batch)
    (accept : K.accepts = Received t.2.1.val) :
    W15.Role H t K m (twins 2153 (shared t.2.1.val 2392 4) (shared t.2.1.val 2396 4) c.batch 0) := by
  refine .pinned rfl ?_ ?_
  · rintro _ ⟨_,_,rfl⟩; simp
  rintro xs z fuel P ok hx _ hr ⟨v,w,rfl⟩ vis
  rw [accept] at ok
  obtain ⟨j,lt,prior⟩ := ok P.done.length _ hx rfl
  rw [P.script_eq,List.getElem?_append_left lt] at prior
  obtain ⟨_,seen,before,⟨a,d,rfl⟩,_⟩ := action P prior
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨w',ew⟩ := vis (k:=0) (j:=1) rfl
  have shown := H.visible_before ev before seen
  obtain ⟨q,eq⟩ := shown (k:=1) (j:=0) rfl
  have left := W15.message F D G ht live (s:=2) (by decide) ev eq before
  have right := W15.message F D G ht live (s:=3) (by decide) ew eq before
  rw [left,right]
  rfl

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.packet
