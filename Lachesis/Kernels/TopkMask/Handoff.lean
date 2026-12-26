import Kernels.TopkMask.Signal
import Kernels.TopkMask.RangeAlu
import Kernels.TopkMask.RangeRows

/-! # The fast path joins the next row (K225–250)

The copy still spends a ticket and clears the slot of the next row.
The ticket is spent only by the block leader. Only the first block
of each group clears, one bin per participating thread. -/

namespace Lachesis.TopkMask.Copy
open Front Flow

variable {S : Launches} {t : S.Thread} {state n m i phase : Nat}
  {bad : Record → Prop} {tail : Route}

def clean (t : S.Thread) (i : Nat) (tail : Route) : Route :=
  if t.2.1.val % 3 = 0 ∧ t.2.2.val < 256 then
    let off := 4 * t.2.2.val + 1024 * ((4*i + 4) % 3)
    Script.put 194 (Action.writes .weak [stateWord t off] [0]) tail
  else tail

def handoff (t : S.Thread) (i phase : Nat) (tail : Route) : Route :=
  let q := Bar.sync (S.prog.env t) Site.copyWait (Bar.sync (S.prog.env t) Site.copyClear (clean t i tail))
  if t.2.2.val = 0 then Signal.mark t 174 (Signal.listen t 181 (3*(phase+1)) q) else q

private theorem clean_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hi : i < 21)
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 752 m (rowRegs t state i phase) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+12) 184 m (rowRegs t state i phase) (clean t i tail) := by
  have h := H.ofText t
  let p := t.2.1.val % 3 = 0 ∧ t.2.2.val < 256
  let v := if p then 0 else 1
  by_cases hp : p
  · rw [clean, ite_eq_left hp]
    refine Go.past (pc := 184) (w := v) h rfl rfl rfl (ite_eq_left hp) ?_
    let u := 4*i+4
    have hu : u < 85 := by unfold u; omega
    let high := AluOp.apply (.mulHi 32 false) [u,2863311531]
    let low := AluOp.apply (.mulLo 32) [u/3,3]
    let off := 4 * t.2.2.val + 1024 * (u%3)
    have ht := hp.2
    obtain ⟨bound, mem⟩ := H.state_at hc (o := off) (by unfold off; omega) (by unfold off; omega)
    have elem : (S.prog.env t).elems (.sp .global) 4 1 (groupBase t state + off) =
        some [stateWord t off] := by rw [Env.elems_one, mem]; rfl
    refine Go.alu (pc := 185) (ns := [i,2]) (w := 4*i) h rfl rfl rfl rfl rfl
      ((a_shl (P := 4) (by decide)).trans (by omega)) ?_
    refine Go.alu (pc := 186) (ns := [4*i,4]) (w := u) h rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
    refine Go.alu (pc := 187) (ns := [u,2863311531]) (w := high) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 188) (ns := [high,1]) (w := u/3) h rfl rfl rfl rfl rfl (slot_div u hu) ?_
    refine Go.alu (pc := 189) (ns := [u/3,3]) (w := low) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 190) (ns := [u,low]) (w := u%3) h rfl rfl rfl rfl rfl (slot_rem u hu) ?_
    refine Go.alu (pc := 191) (ns := [u%3,1024]) (w := 1024 * (u%3)) h rfl rfl rfl rfl rfl
      ((a_wide (by omega) (by decide)).trans (Nat.mul_comm ..)) ?_
    refine Go.alu (pc := 192) (ns := [groupBase t state + t.2.2.val * 4,1024 * (u%3)])
      (w := groupBase t state + off) h rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_add]; unfold off at *; omega
    refine Go.alu (pc := 193) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Action.store (pc := 194) (vs := [0]) (tag := some 194)
      h rfl rfl ?_ rfl elem Script.puts ?_
    · change some (ofInt 64 (((groupBase t state + off : Nat) : Int) + 0)) = _
      rw [Int.add_zero, ofInt_nat (by omega)]
    refine Go.jump (pc := 195) h rfl rfl ?_
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont
  · rw [clean, ite_eq_right hp]
    exact Go.taken (pc := 184) (w := v) h rfl rfl rfl (by simp [v,hp]) (cont.mono (by omega))

theorem handoff_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hi : i < 21) (hs : phase ≤ 100)
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 752 (m+2) (rowRegs t state i (phase+1)) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+24) 172 m (rowRegs t state i phase) (handoff t i phase tail) := by
  have h := H.ofText t
  have hu := lt_of_lt_of_eq t.2.2.isLt hc.nthreads
  have inc : AluOp.apply (.add 32) [phase,1] = phase+1 :=
    (a_add ..).trans (Nat.mod_eq_of_lt (by omega))
  have after := Bar.go (pc := Site.copyWait) (m := m) (n := n+12) H rfl rfl
    (Bar.go (pc := Site.copyClear) (m := m+1) (n := n+11) H rfl rfl (clean_go H hc hi cont))
  refine Go.alu (pc := 172) (ns := [t.2.2.val,0]) h rfl rfl rfl rfl rfl (Reset.nonzero hu) ?_
  dsimp only [handoff]
  by_cases he : t.2.2.val = 0
  · rw [ite_eq_left he]
    have eq := ind_zero (not_not.mpr he)
    refine Go.past (pc := 173) h rfl rfl rfl eq ?_
    refine Signal.mark_go (pc := 174) (d := 154) H hc (.inl ⟨rfl,rfl⟩) rfl ?_
    refine Go.alu (pc := 177) (ns := [t.2.2.val,0]) h rfl rfl rfl rfl rfl (Reset.nonzero hu) ?_
    refine Go.alu (pc := 178) (ns := [phase,1]) h rfl rfl rfl rfl rfl inc ?_
    refine Go.past (pc := 179) h rfl rfl rfl eq ?_
    refine Go.alu (pc := 180) (ns := [phase+1,3]) (w := 3*(phase+1))
      h rfl rfl rfl rfl rfl (by rw [a_mul]; omega) ?_
    refine Signal.listen_go (pc := 181) (d := 157) (threshold := 3*(phase+1))
      H hc (.inl ⟨rfl,rfl⟩) rfl rfl (by omega) (by omega) ?_
    intro x y
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) after
  · rw [ite_eq_right he]
    have ne : ind (t.2.2.val ≠ 0) ≠ 0 := by rw [ind_one he]; decide
    refine Go.taken (pc := 173) h rfl rfl rfl ne ?_
    refine Go.alu (pc := 177) (ns := [t.2.2.val,0]) h rfl rfl rfl rfl rfl (Reset.nonzero hu) ?_
    refine Go.alu (pc := 178) (ns := [phase,1]) h rfl rfl rfl rfl rfl inc ?_
    refine Go.taken (pc := 179) h rfl rfl rfl ne ?_
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (after.mono (by omega))

end Lachesis.TopkMask.Copy
#print axioms Lachesis.TopkMask.Copy.handoff_go
