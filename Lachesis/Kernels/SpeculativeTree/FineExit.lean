import Kernels.SpeculativeTree.FineReadback

/-! # PC 669–679. Only thread zero stores the token, at the stopped row. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (row)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j m : Nat}

def tokenWrite (x : Batch) (t : S.Thread) :=
  wordWrite (S:=S) x t .predict (row x t.2.1.val) (result x t.2.1.val)

def storeSteps (t : S.Thread) := if t.2.2.val = 0 then 11 else 6

def storeEvents (x : Batch) (t : S.Thread) (j : Nat) :=
  (if t.2.2.val = 0 then argEvents (S:=S) t.1 0 (j+5) 1 ++ [(j+9,tokenWrite x t)]
  else []) ++ [(j+(storeSteps t-1),⟨[[.exit]],[]⟩)]

def exitSteps (x : Batch) (t : S.Thread) := readSteps x t.2.1.val + storeSteps t

def exitEvents (x : Batch) (t : S.Thread) (j m : Nat) (d : Told) :=
  finalReads x t j m d ++ storeEvents x t (j+readSteps x t.2.1.val)

include H
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

theorem write_token (ht : t.1.val%3 = 2)
    (ok : ∀ p v, allow (argumentRead (S:=S) t.1 p 0 p.size (.num v)))
    (p : T.Walk j j 669 m (at669 (calls (t.1.val/3)) t) []) :
    T.Walk j (j+storeSteps t) (S.prog.env t).code.length m []
      (storeEvents (calls (t.1.val/3)) t j) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let u := t.2.2.val
  let r := row x b
  have h := H.final_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have ⟨hb,hu⟩ := (H.thread_lt t).2.2 ht
  have hr : r < x.rows := Chunk.row_lt hx hb
  have hv : 0 < x.vocab := lt_of_lt_of_le (by decide : 0 < 128000) hx.width.1
  have hv' : x.vocab ≤ 2097152 := hx.chunks.2.2.2
  have hv32 : result x b < 2^32 := (result_lt hv b).trans_le (by omega)
  have hrows := hx.batch.2
  have h32 : x.rows < 2^32 := by omega
  have h64 : x.rows < 2^64 := by omega
  have q := p.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (Chunk.nonzero hu)
  have q := q.alu (ns:=[x.rows]) (w:=x.rows) h rfl rfl rfl rfl rfl
    (by rw [a_cvt,Nat.mod_eq_of_lt h32,Nat.mod_eq_of_lt h64])
  have q := q.alu (ns:=[r,x.rows]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt (hr.trans h64),Nat.mod_eq_of_lt h64,ind_zero hr.not_ge])
  have q := q.alu (ns:=[ind (u ≠ 0),0]) (w:=ind (u ≠ 0)) h rfl rfl rfl rfl rfl
    (by unfold ind;split <;>rfl)
  have q := q.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
  simp only [ind_eq,not_not] at q
  by_cases hl : t.2.2.val = 0
  · rw [ite_eq_left hl] at q
    have q := H.args q h (a:=0) (r:=623) (l:=1) (by decide)
      (by rw [H.final_program ht]; exact finalText.at674) ok
    have eq : S.launches[t.1].ℓ.arg 0 = x.ptr .predict := by
      rw [KLaunch.arg,(H.final_shape ht).2.2.2]
      rfl
    have q := q.alu (ns:=[x.ptr .predict]) h rfl rfl (by rw [←eq];rfl) rfl rfl (a_mov _)
    have q := q.alu (ns:=[r,2]) h rfl rfl rfl rfl rfl (Loop.shift2 (hr.trans h32))
    have ha := H.addr_lt64 t .predict r hr
    have q := q.alu (ns:=[x.ptr .predict,4*r]) (w:=x.addr .predict r) h rfl rfl rfl rfl rfl
      (by rw [a_add]; exact Nat.mod_eq_of_lt ha)
    have q := H.store (t:=t) (a:=.predict) (i:=r) (v:=result x b) q h rfl rfl
      (Loop.disp rfl ha) hr hv32 rfl
    simp only [storeSteps,storeEvents,ite_eq_left hl]
    exact q.exit h rfl rfl
  · rw [ite_eq_right hl] at q
    simp only [storeSteps,storeEvents,ite_eq_right hl]
    exact q.exit h rfl rfl

theorem exit (ht : t.1.val%3 = 2) (ok : ExitReads (S:=S) (calls (t.1.val/3)) t m allow)
    (p : T.Walk j j 661 m (lastRegs (calls (t.1.val/3)) t) []) :
    let x := calls (t.1.val/3)
    ∃ d, T.Walk j (j+exitSteps x t) (S.prog.env t).code.length (m+1) []
      (exitEvents x t j m d) := by
  intro x
  have hx := H.inputs t.1
  have hv : 0 < x.vocab := lt_of_lt_of_le (by decide : 0 < 128000) hx.width.1
  obtain ⟨d,q⟩ := readback H ht hv hx.chunks.2.2.2 ok p
  unfold exitSteps
  rw [←Nat.add_assoc]
  exact ⟨d,q.join (write_token H ht ok.params q.resume)⟩

end Lachesis.SpeculativeTree.Fine
