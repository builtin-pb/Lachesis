import Proofs.Snapshot.Shared.Project.Score

/-!
# Checking one control region of a meeting word

Use the number of listed sites below a PC as a potential. All arcs,
including the fall-through allowed past an invalid step, must increase
it by exactly the number of meetings on that instruction. The test
does not require a fixed path or a fixed number of records.
-/
namespace Lachesis.Project.Trace
open Flow Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {a b i k p q : Nat} {w : List Nat}

namespace Score

def count (w : List Nat) (p : Nat) := (w.takeWhile (· < p)).length

def arc (w : List Nat) (p : Nat) (hit : Bool) (q : Nat) :=
  count w q == count w p + hit.toNat

def scan (p q : Nat) (w : List Nat) (code : List Line) : Bool :=
  count w p == 0 && count w q == w.length &&
    (List.range' p (q-p)).all fun pc =>
      code[pc]?.any fun (g,o) =>
        let hit := o.mask.isSome
        (!hit || w[count w pc]? == some pc) && arc w pc hit (pc+1) &&
          (succs pc g o).all (arc w pc hit) && !(o matches .exit)

private theorem follows [DecidableEq L] (cert : scan p q w e.code)
    (lo : p ≤ (x.st i).pc) (hi : (x.st i).pc < q)
    (live : i < rs.length) (ok : x.Tick i) :
    count w (x.st (i+1)).pc = count w (x.st i).pc + (meeting e.code (x.st i).pc).toNat := by
  obtain ⟨g,o,site,path,_⟩ := (x.step (List.getElem?_eq_getElem live)).frame
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 (x.st i).pc
    (List.mem_range'.mpr ⟨(x.st i).pc-p,by omega,by omega⟩)
  simp only [site,Option.any_some,Bool.and_eq_true,arc,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨_,next⟩,targets⟩,stop⟩ := h
  by_cases hit : meeting e.code (x.st i).pc = true
  · rw [ok.2 hit]
    simpa only [meeting,site,Option.any_some] using next
  simp only [meeting,site,Option.any_some] at hit ⊢
  rcases path with same|adv|⟨_,rfl⟩|edge
  · simp [same,hit]
  · rw [adv]; exact next
  · contradiction
  exact targets _ edge

theorem of_passage [DecidableEq L] (path : x.Passage a b p q)
    (first : a ≤ rs.length → (x.st a).pc = p)
    (cert : scan p q w e.code) : x.Score a b w := by
  obtain ⟨both,test⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨zero,len⟩ := Bool.and_eq_true_iff.mp both
  have word (k) (lo : a ≤ k) (hi : k ≤ b) (le : k ≤ rs.length)
      (ok : x.Ticks a k) :
      (x.st k).meets = (x.st a).meets + count w (x.st k).pc := by
    induction k,lo using Nat.le_induction with
    | base => rw [first le,beq_iff_eq.mp zero,Nat.add_zero]
    | succ k ge ih =>
      obtain ⟨l,r⟩ := path.inside ge hi (by omega)
      have step := ok ge (Nat.lt_succ_self _)
      rw [step.1,follows cert l r le step,ih (by omega) (by omega) (fun _ y z =>
        ok y (z.trans (Nat.lt_succ_self _))),Nat.add_assoc]
  refine ⟨path.le,?_,?_⟩
  · intro le ok
    rw [word b path.le le_rfl le ok,path.endAt le,beq_iff_eq.mp len]
  intro k l h live ok mask
  obtain ⟨lo,hi⟩ := path.inside l h live.le
  obtain ⟨g,o,site,_⟩ := (x.step (List.getElem?_eq_getElem live)).frame
  have check := List.all_eq_true.mp test (x.st k).pc
    (List.mem_range'.mpr ⟨(x.st k).pc-p,by omega,by omega⟩)
  simp only [meeting,site,Option.any_some] at mask
  simp only [site,Option.any_some,Bool.and_eq_true,mask,Bool.not_true,
    Bool.false_or,beq_iff_eq] at check
  exact ⟨_,word k l h.le live.le ok,check.1.1.1⟩

end Score
end Lachesis.Project.Trace
