import Proofs.Snapshot.Shared.Project.Relay
import Proofs.Snapshot.Shared.Project.Head

/-!
# Boundaries of sparse and straight-line pieces

A transfer preserving the named values can include arbitrary loops. A
straight-line piece retains a record index for each site. A branch on
a known register selects one successor on all issued traces.
-/

namespace Lachesis.Project

open Flow

def unmasked (code : List Line) (p : Nat) := code[p]?.any fun l => l.2.mask.isNone

def straight (code : List Line) (a n : Nat) : Bool :=
  decide (a + n ≤ code.length) && code.zipIdx.all fun ⟨(_,o),p⟩ =>
    if a ≤ p ∧ p < a+n then !Warp.isBranch o && o.mask.isNone && !(o matches .exit)
    else true

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  (x : Trace e rs) (start : x.st 0 = e.start)
  {i j p a b n : Nat} {xs ys : Fields} {ρ : Valuation}

include start

theorem Trace.clear (pc : (x.st i).pc = p) (live : i ≤ rs.length)
    (h : unmasked e.code p) : (x.st i).fault = false := by
  rw [← pc] at h
  unfold unmasked at h
  cases site : e.code[(x.st i).pc]? with
  | none => rw [site] at h; contradiction
  | some l =>
    obtain ⟨g,o⟩ := l
    exact x.unfaulted start live site (by simpa [site] using h)

theorem Relay.valuesAt {ps out : List Nat} {vs : Values}
    (ok : check e.code b out ps a xs = some ys)
    (final : unmasked e.code b)
    (res : values ρ ys = vs)
    (atI : i ≤ rs.length → Entry a (values ρ xs) (x.st i)) :
    ∃ j, x.Passage i j a b ∧ (j ≤ rs.length → Entry b vs (x.st j)) := by
  obtain ⟨j,line,live⟩ := run x start ok
    (fun le => ⟨(atI le).1,(entry_iff.mp (atI le)).2.2⟩)
  refine ⟨j,line,fun hj => ?_⟩
  rw [← res,entry_iff]
  exact ⟨line.endAt hj,x.clear start (line.endAt hj) hj final,live hj⟩

theorem Trace.sequential (pc : i ≤ rs.length → (x.st i).pc = a)
    (seg : straight e.code a n) {m : Nat} (len : m ≤ n) (hj : i + m ≤ rs.length) :
    (x.st (i+m)).pc = a+m := by
  obtain ⟨size,lines⟩ := Bool.and_eq_true_iff.mp seg
  have bound := of_decide_eq_true size
  induction m with
  | zero => exact pc hj
  | succ m ih =>
    have prev := ih (by omega) (by omega)
    have step := x.step (List.getElem?_eq_getElem (show i+m < rs.length by omega))
    obtain ⟨g,o,site,edge,_⟩ := step.frame
    have ok := List.all_eq_true.mp lines ((g,o),(x.st (i+m)).pc)
      (List.mk_mem_zipIdx_iff_getElem?.2 site)
    have limits : a ≤ (x.st (i+m)).pc ∧ (x.st (i+m)).pc < a+n := by omega
    simp only [limits,and_self,ite_true,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at ok
    by_cases last : (x.st (i+m+1)).pc = e.code.length
    · have skip : Warp.isBranch o = false → o ≠ .exit →
          ∀ q ∈ Warp.succs (x.st (i+m)).pc g o, q = (x.st (i+m)).pc + 1 := by
        cases o <;> simp [Warp.isBranch,Warp.succs]
      have ne : o ≠ .exit := by rintro rfl; have := ok.2; contradiction
      rw [show i + (m+1) = i+m+1 from rfl,last]
      rcases edge with stay | advance | ⟨_,bad⟩ | inList
      · omega
      · omega
      · contradiction
      have := skip ok.1.1 ne _ inList
      omega
    have hf := x.unfaulted start (by omega) site ok.1.2
    exact (Issued.simple step site ok.1 last hf).2.2.trans (congrArg Nat.succ prev)

theorem Trace.stretch (pc : i ≤ rs.length → (x.st i).pc = a)
    (seg : straight e.code a n) : x.Passage i (i+n) a (a+n) ∧
      ∀ j, i ≤ j → j < i+n → j ≤ rs.length → (x.st j).pc = a+(j-i) := by
  have reg (j) (lo : i ≤ j) (hi : j < i+n) (live : j ≤ rs.length) :
      (x.st j).pc = a+(j-i) := by
    have := x.sequential start pc seg (m := j-i) (by omega) (by omega)
    rwa [Nat.add_sub_of_le lo] at this
  exact ⟨⟨by omega,by omega,fun j lo hi live => by rw [reg j lo hi live]; omega,
    x.sequential start pc seg le_rfl⟩,reg⟩

theorem Trace.branch {g : Guard Nat} {dest : Nat} {on : Bool}
    (site : e.code[p]? = some (g,.bra dest))
    (pc : (x.st i).pc = p) (test : Guard.eval e (x.st i) g = some on)
    (lt : i < rs.length) :
    (x.st (i+1)).pc = (if on then dest else p+1) ∧
      (x.st (i+1)).regs = (x.st i).regs := by
  rw [← pc] at site
  have hf := x.unfaulted start lt.le site rfl
  have step := x.step (List.getElem?_eq_getElem lt)
  cases on
  · have skip := Flow.skip site test hf
    have ready : Ready e (x.st i) := ⟨_,_,skip.1⟩
    obtain ⟨_,eq⟩ := skip.2 _ _ (ready.valid step)
    rw [eq,← pc]
    exact ⟨rfl,rfl⟩
  have ready : Ready e (x.st i) := Can.valid site test hf ⟨(),_,_,rfl⟩
  obtain ⟨⟨⟩,go⟩ := took site test hf (ready.valid step)
  simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at go
  rw [← go.2]
  exact ⟨rfl,rfl⟩

theorem Trace.jump {d dest v : Nat}
    (site : e.code[p]? = some (some (d,true),.bra dest))
    (pc : (x.st i).pc = p) (read : (x.st i).regs d = some v) (lt : i < rs.length) :
    (x.st (i+1)).pc = (if v = 0 then p+1 else dest) ∧
      (x.st (i+1)).regs = (x.st i).regs := by
  have test : Guard.eval e (x.st i) (some (d,true)) = some (v != 0) := by
    simp [Guard.eval,TState.val,read]
  by_cases hz : v = 0 <;> simpa [hz] using x.branch start site pc test lt

end Lachesis.Project
