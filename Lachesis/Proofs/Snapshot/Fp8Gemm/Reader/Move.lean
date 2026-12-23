import Proofs.Snapshot.Fp8Gemm.Reader.Control

/-!
# Crossing the work between successive responses

The loader's two loops, the MMA loop and the output computations may
take different lengths even for threads in the same cluster.
-/
namespace Lachesis.Gemm.Reader

open Project Flow Front Scheduler

variable {ℓ : KLaunch} {u t a b i j n : Nat} {rs : List (StepOut Loc)}
  (d : Client)
  (x : Trace (ℓ.env program u t) rs) (start : x.st 0 = (ℓ.env program u t).start)

local notation "S" => sites d

include start

theorem enter (entry : i ≤ rs.length → (x.st i).pc = (S).first) :
    ∃ j, x.Passage i j (S).first (S).header ∧
      (j ≤ rs.length → Entry (S).header (cursor S 0) (x.st j)) := by
  have pass := checked d
  simp only [checks,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨first,last⟩,_⟩,_⟩,_⟩,ok⟩,_⟩,_⟩ := pass
  cases hs : setup S with
  | none => rw [hs] at ok; contradiction
  | some ys =>
    rw [hs] at ok
    have res : values (args 0 false) ys = cursor S 0 := eq_of_beq ok
    exact Relay.valuesAt x start hs last res fun le =>
      ⟨entry le,x.clear start (entry le) le first,trivial⟩

theorem seek (head : i ≤ rs.length → Entry (S).header (cursor S n) (x.st i)) :
    ∃ j, x.Passage i j (S).header (S).probe ∧
      (j ≤ rs.length → Entry (S).probe (cursor S n) (x.st j)) := by
  have pass := checked d
  simp only [checks,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨⟨_,endAt⟩,_⟩,_⟩,_⟩,ok⟩,_⟩ := pass
  obtain ⟨j,line,live⟩ := x.cross (a := (S).header) (b := (S).probe)
    (ds := [(S).index,(S).parity]) ok (i := i)
    (fun le => by rw [(head le).1]; exact ⟨le_rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1⟩)
  refine ⟨j,line,fun le => ⟨line.endAt le,x.clear start (line.endAt le) le endAt,?_⟩⟩
  have keep := (head (line.le.trans le)).2.2
  simp only [cursor,Has] at keep ⊢
  rw [live le _ List.mem_cons_self,live le _ (List.mem_cons_of_mem _ List.mem_cons_self)]
  exact keep

theorem resume {ok : Bool} (read : i ≤ rs.length →
    Entry ((S).probe+23) (sampled S n ok) (x.st i)) :
    ∃ j, x.Passage i j ((S).probe+23) (S).branch ∧
      (j+1 ≤ rs.length → if ok then Entry (S).header (cursor S (n+1)) (x.st (j+1))
        else (x.st (j+1)).pc = (S).branch+1) := by
  have pass := checked d
  simp only [checks,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨_,header⟩,_⟩,_⟩,last⟩,_⟩,_⟩,test⟩ := pass
  obtain ⟨ys,hs,good⟩ : ∃ ys, finish S = some ys ∧ correct S ys := by
    cases hs : finish S with
    | none => rw [hs] at test; contradiction
    | some ys => exact ⟨ys,rfl,by rw [hs] at test; exact test⟩
  obtain ⟨j,line,before⟩ := Relay.valuesAt x start hs last (correct.holds good n ok) read
  refine ⟨j,line,?_⟩
  intro le
  obtain ⟨pc,_,status,live⟩ := before (by omega)
  obtain ⟨whereAt,same⟩ := x.jump start (backedge d) pc status le
  cases ok
  · exact whereAt
  change Entry _ _ _
  have atHead : (x.st (j+1)).pc = (S).header := whereAt
  refine ⟨atHead,x.clear start atHead le header,?_⟩
  simp only [cursor,Has,same] at live ⊢
  exact live

end Lachesis.Gemm.Reader
