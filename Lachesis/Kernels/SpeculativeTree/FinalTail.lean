import Kernels.SpeculativeTree.FinalAttempt
import Kernels.SpeculativeTree.FinalInitial

/-! # Final's guarded prediction slot, even on a failed path

The unsigned comparison tests the same low 64 bits used in the
subsequent byte displacement. The address base is a launch argument. -/
namespace Lachesis.SpeculativeTree.Last.Raw
open Front Lachesis.Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
  {s z : State} {rs : List Record} {r : Record} {i w : Nat}

theorem live (h : Next (S.prog.env t) s r z) : ¬Exited (S.prog.env t) s := by
  intro dead
  rcases h with v|f
  · exact dead.no_valid _ _ v
  · exact f.noStep.1 dead

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
include H ht in
theorem tail (pc : s.pc = 669) (kn : Knows s (location (calls (t.1.val/3)) t w))
    (run : Issues (S.prog.env t) s rs z)
    (hs : ∀ j ≤ i, ∀ u, rs[j]? = some u → Supplied (S:=S) t.1 u)
    (hr : rs[i]? = some r) :
    Bounded (calls (t.1.val/3)) t r := by
  let x := calls (t.1.val/3)
  let u := t.2.2.val
  let idx := w%2^64
  have h := H.final_text (t:=t) ht
  obtain ⟨T,start,_,_,get⟩ := AllReduce.Track.extend (good:=fun _ => True) run
    (fun _ _ => trivial) none (by simp)
  have p : T.Walk 0 0 669 s.meets (location x t w) [] :=
    ⟨.nil,by rw [start]; exact ⟨pc,rfl,kn,trivial⟩⟩
  have hlen := (List.getElem?_eq_some_iff.mp hr).1
  have done {b : Regs} {l : Nat} {evs} (q : T.Walk 0 l 679 s.meets b evs)
      (ok : ∀ j a, (j,a) ∈ evs → Bounded x t a) : Bounded x t r := by
    have q := q.exit h rfl rfl
    have lt : i < l+1 := by
      by_contra! bad
      have hn := live (get (List.getElem?_eq_getElem (bad.trans_lt hlen))).2
      exact hn (by rw [Exited,q.here.pc,List.getElem?_eq_none (by omega)])
    obtain ⟨eq,_⟩ := get hr
    rw [← eq]
    rcases (q.path.at_step (Nat.zero_le _) lt).2 with empty|mem
    · rw [empty]; simp [Bounded]
    rcases List.mem_append.mp mem with h|h
    · exact ok _ _ h
    · rw [(Prod.mk.inj (List.mem_singleton.mp h)).2]; simp [Bounded]
  have hu : u < 2^32 := ((H.thread_lt t).2.2 ht).2.trans (by decide)
  have h32 : x.rows < 2^32 := (H.inputs t.1).batch.2.trans_lt (by decide)
  have h64 : x.rows < 2^64 := h32.trans (by decide)
  have p := p.alu (ns:=[u,0]) (w:=ind (¬ u = 0)) h rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt hu]; rfl)
  have p := p.alu (ns:=[x.rows]) (w:=x.rows) h rfl rfl rfl rfl rfl
    (by rw [a_cvt,Nat.mod_eq_of_lt h32,Nat.mod_eq_of_lt h64])
  have p := p.alu (ns:=[w,x.rows]) (w:=ind (x.rows ≤ idx)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt h64])
  have p := p.alu (ns:=[ind (¬ u = 0),ind (x.rows ≤ idx)])
    (w:=ind (¬u = 0 ∨ x.rows ≤ idx)) h rfl rfl rfl rfl rfl ind_or
  have p := p.branch (w:=ind (¬u = 0 ∨ x.rows ≤ idx)) h rfl rfl rfl
  by_cases guard : ¬u = 0 ∨ x.rows ≤ idx
  · rw [ind_one guard,ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
    exact done p (by simp)
  rw [ind_zero guard,ite_eq_left rfl] at p
  have lo : idx < x.rows := lt_of_not_ge (fun ge => guard (.inr ge))
  by_cases short : i < 5
  · have em := (p.path.at_step (Nat.zero_le i) short).2.resolve_right (by simp)
    rw [←(get hr).1,em]; simp [Bounded]
  have h5 : 5 < rs.length := by omega
  have g := List.getElem?_eq_getElem h5
  have good := hs 5 (by omega) _ g
  rw [←(get g).1] at good
  obtain ⟨q,p,qok⟩ := pointer H ht p good
  have p := p.alu (ns:=[x.ptr .predict]) h rfl rfl rfl rfl rfl (a_mov _)
  have shift : (AluOp.shl 64).apply [w,2] = 4*idx := by
    rw [a_shl (P:=4) rfl,← Nat.mod_mul_mod, Nat.mod_eq_of_lt (by unfold idx at *; omega), Nat.mul_comm]
  have p := p.alu (ns:=[w,2]) (w:=4*idx) h rfl rfl rfl rfl rfl shift
  have p := p.alu (ns:=[x.ptr .predict,4*idx]) (w:=x.addr .predict idx) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (H.addr_lt64 t .predict idx lo))
  obtain ⟨ok,p⟩ := attempt H ht (a:=.predict) (index:=idx) p rfl lo rfl rfl rfl
  apply done p
  intro j a hm
  rcases List.mem_append.mp hm with h|h <;> cases List.mem_singleton.mp h
  · exact qok
  · exact ok

end Lachesis.SpeculativeTree.Last.Raw
