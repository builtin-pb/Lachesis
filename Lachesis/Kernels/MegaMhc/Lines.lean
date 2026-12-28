import Kernels.MegaMhc.Globals
import Kernels.MegaMhc.Sound
import Proofs.Kit.ApproxTotal

/-! # No line of the text fails

Each item of a leg, by its line and the terms of its operands, has what its line asks (`fit`): its numbers are in the array or the buffer and rightly aligned, its barrier's count is one, its map is there. So its record has no failure, but at a meeting that is missed (`Ways.no_fail`), and it has a step (`Ways.can`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- `n` bytes from an address in the shared array, rightly aligned. -/
def shFit (n : Nat) (a : Term) : Bool := (shAt a).any fun p => decide (0 < n ∧ n ≤ p.2.size.2 ∧ p.1 + p.2.size.1 ≤ smBytes ∧ p.2.size.2 % n = 0 ∧ p.1 % n = 0 ∧ 1024 % n = 0)
def countFit (n : Nat) : Bool := decide (0 < n % 2 ^ 32 ∧ n % 2 ^ 32 < 2 ^ 20)
/-- What a line asks of its operands, but for a buffer's addresses, the boxes and the products. -/
noncomputable def fit : Instr Nat → List Term → Bool
  | .fence _, _ | .asyncWait _, _ | .groupCommit _, _ | .exit, _ | .alu .., _ | .unpack .., [_] | .approx .., _ => true
  | .policy _, [.lit n] => cachePolicies.contains (n % 2 ^ 64)
  | .prefetchMap _, [.lit n] => (tileOf n).isSome
  | .ld _ (.sp .param) w ds _, [.lit v] => decide (ds.Nodup ∧ (2 ^ 18 ≤ v ∧ v % 2 ^ 18 + w * ds.length ≤ psize (v / 2 ^ 18 - 1) ∧ 0 < w * ds.length) ∧ v % (w * ds.length) = 0 ∧ 8 % (w * ds.length) = 0)
  | .ld _ (.sp .shared) w ds _, [a] => decide ds.Nodup && shFit (w * ds.length) a
  | .st _ (.sp .shared) w _ xs, a :: _ => shFit (w * xs.length) a
  | .atom _ (.sp .shared) 4 (.alu op) _ _ [_], [a, _] => decide ((AtomOp.alu op).arity = 1) && shFit 4 a
  | .mbInit .., [a, .lit n] => countFit n && shFit 8 a
  | .arrive _ (.sp .shared) .., [a, .lit n, _] => countFit n && shFit 8 a
  | .waitLoop _ _ d _ .parity _ [] d' false (some _), [a, _, _] => Nat.beq d d' && shFit 8 a
  | .commit _ none, [a] => shFit 8 a
  | .ld _ (.sp .global) _ ds _, [_] | .ld _ .generic _ ds _, [_] => decide ds.Nodup
  | .st _ (.sp .global) .., _ :: _ => true
  | .atom _ (.sp .global) 4 (.alu op) _ _ [_], [_, _] | .redAsync _ 4 (.alu op) _ _ none, [_, _] => decide ((AtomOp.alu op).arity = 1)
  | .spin _ (.sp .global) 4 d _ [(.setp .ne 32 false, p, [.reg d', .imm 0])] p' true, _ :: _ => Nat.beq d' d && Nat.beq p' p && !Nat.beq p d
  | .cpBulk .., _ | .mma .., _ => true
  | _, _ => false
set_option maxRecDepth 100000 in
private theorem fit_all : (Tag.all.all fun t => t.log.items.all fun it => it.stop || fit (lines it.pc).2 it.args) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem bulk_all : (Tag.all.all fun t => t.log.items.all fun it => match (lines it.pc).2 with
  | .cpBulk .. | .mma .. => match it.place with | some (.fill ..) | some (.save ..) | some (.mma ..) => true | _ => false
  | .ld _ .generic w ds _ => decide (w * ds.length = 4 ∧ it.args = [scaleT])
  | _ => true) = true := by decide +kernel

theorem Rel.grain (r : Rel) (w l : Nat) : r.at w l % r.size.2 = 0 := by cases r <;> simp only [Rel.at, Rel.size] <;> omega

/-- A record in which no line has failed. -/
def Clean (r : StepOut Loc) : Prop := ∀ st ∈ r.own, Ev.fail ∉ st

theorem shFit_ok {k : Job} {t : Thread k} {ρ : Valuation} {w L d B n : Nat} (N : Nums k t ρ w L d B) {a : Term} (h : shFit n a = true) : ∃ o, a.eval ρ = 1024 + o ∧ o + n ≤ smBytes ∧ 0 < n ∧ o % n = 0 ∧ 1024 % n = 0 := by
  obtain ⟨⟨o, r⟩, h1, h2⟩ := Option.any_eq_some h
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := of_decide_eq_true h2
  dsimp only at h3 h4 h5 h6 h7
  obtain ⟨e, e'⟩ := shAt_eval h1 N.lane.1 N.warp.1 N.lane.2 N.warp.2 h5
  refine ⟨_, e, by omega, h3, ?_, h8⟩
  rw [Nat.add_mod, h7, Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h6).trans (Nat.dvd_of_mod_eq_zero (r.grain w L)))]; simp

section
variable {S : Launches} {X : Run S} {W : Ways X} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {s s' : State} {r : StepOut Loc}

/-- **A line that is no meeting does not fail.** -/
theorem Ways.clean (hx : W.tag u j = some x) (hit : it ∈ x.1.log.items) (hs : it.stop = false) (I : it.Is (S.prog.env u) (W.val u j) (lines it.pc) s) (hn : Next (S.prog.env u) s r s') : Clean r := by
  have f := W.fits u
  have H := X.setup u.1
  have ok := W.tag_ok u hx
  have hw : (W.who u).At (j + (W.who u).skip) x := Who.at_of f.w hx
  have N := W.nums hx hw
  have hfit := List.all_eq_true.1 (List.all_eq_true.1 fit_all x.1 (Tag.mem_all _ ok)) it hit
  rw [hs, Bool.false_or] at hfit
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 (List.all_eq_true.1 item_place x.1 (Tag.mem_all _ ok)) it hit)
  have ho : it.on = none := by unfold Item.place at hp; cases h : it.on with | none => rfl | some => simp [h] at hp
  have A := I.at_ (W.coded u) hn ho
  replace hp : place (lines it.pc).2 it.args = some p := by unfold Item.place at hp; simpa [ho] using hp
  have R := place_rec H N A hp
  -- a buffer's address
  have glob {st n a} (hg : p = .gl st n a) : ∃ b o, a.eval (W.val u j) = Buf.addr (Job.ℓ ⟨S, u.1⟩) b + o ∧ o + n ≤ b.bytes (Job.rows ⟨S, u.1⟩) ∧ 0 < n ∧ (Buf.addr (Job.ℓ ⟨S, u.1⟩) b + o) % n = 0 := by
    have hh := List.all_eq_true.1 (List.all_eq_true.1 heap_ok x.1 (Tag.mem_all _ ok)) it hit
    rw [show it.place = some p by unfold Item.place; simpa [ho] using hp, hg] at hh
    simp only [heapOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, decide_eq_true_eq] at hh
    obtain ⟨⟨st', n', g⟩, hm, ⟨rfl, rfl⟩, rfl⟩ := hh
    dsimp only at hm ⊢
    obtain ⟨hf, hb⟩ := heap_range f hw hm
    rw [W.rows_eq] at hb
    obtain ⟨h1, h2, h3⟩ := Glo.whole ok hm (W.who u) x.2
    exact ⟨_, _, by rw [Term.eval_given (fun v hv => W.val_low u hx hv) (Glo.given _), Glo.eval H (W.words u) f hf hb], hb, h1, H.multiple h2 h3⟩
  have form : formed (lines it.pc).2 = true := by obtain ⟨g, h1, -⟩ := A.here; exact (lineOk_parts (W.coded u _ _ h1).2).1
  have hb := List.all_eq_true.1 (List.all_eq_true.1 bulk_all x.1 (Tag.mem_all _ ok)) it hit
  rw [show it.place = some p by unfold Item.place; simpa [ho] using hp] at hb
  generalize (lines it.pc).2 = l at *
  generalize it.args = as at *
  unfold fit at hfit
  split at hfit
  · rw [A.fence]; simp [Clean]
  · rw [A.asyncWait]; simp [Clean]
  · rw [A.groupCommit]; simp [Clean]
  · rw [A.exit.1]; simp [Clean]
  · rw [(A.alu form).1]; simp [Clean]
  · rw [(A.unpack (by simpa [formed] using form)).1]; simp [Clean]
  · rw [(A.approx (by simpa [formed] using form) (Float.holds_total _ _ _)).1]; simp [Clean]
  · rw [A.policy (by rw [show (S.prog.env u).policy _ = _ from env_policy (k := ⟨S, u.1⟩) (t := u.2) _, Bool.or_eq_true]; exact .inl hfit)]; simp [Clean]
  · obtain ⟨⟨i, b⟩, h1⟩ := Option.isSome_iff_exists.1 hfit
    obtain ⟨rfl, ht⟩ := tileOf_eq h1
    rw [A.prefetchMap (Option.isSome_iff_exists.2 ⟨_, (H.tensor (t := u.2) ht).1⟩)]; simp [Clean]
  · obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true hfit
    obtain ⟨_, _, rfl, -⟩ := A.ld_param H h1 h2 h3 h4; simp [Clean]
  · rw [Bool.and_eq_true] at hfit
    obtain ⟨o, h1, h2, h3, h4, h5⟩ := shFit_ok N hfit.2
    rw [List.map_singleton, h1] at A
    obtain ⟨_, _, rfl, -⟩ := A.ld_shared H (of_decide_eq_true hfit.1) h2 h3 h4 h5; simp [Clean]
  · obtain ⟨o, h1, h2, h3, h4, h5⟩ := shFit_ok N hfit
    rw [List.map_cons, h1] at A
    rw [A.st_shared H h2 h3 h4 h5]; simp [Clean]
  · rw [Bool.and_eq_true] at hfit
    obtain ⟨o, h1, h2, h3, h4, h5⟩ := shFit_ok N hfit.2
    rw [List.map_cons, h1] at A
    obtain ⟨_, _, rfl, -⟩ := A.atom_shared H (of_decide_eq_true hfit.1) h2 h4; simp [Clean]
  · rw [Bool.and_eq_true] at hfit
    obtain ⟨o, h1, h2, h3, h4, h5⟩ := shFit_ok N hfit.2
    rw [List.map_cons, h1] at A
    rw [A.mbInit_at H (of_decide_eq_true hfit.1) h2 h4]; simp [Clean]
  · rw [Bool.and_eq_true] at hfit
    obtain ⟨o, h1, h2, h3, h4, h5⟩ := shFit_ok N hfit.2
    rw [List.map_cons, h1] at A
    obtain ⟨_, _, rfl, -⟩ := A.arrive_at H (of_decide_eq_true hfit.1) h2 h4; simp [Clean]
  · rw [Bool.and_eq_true, Nat.beq_eq] at hfit
    obtain ⟨rfl, hfit⟩ := hfit
    obtain ⟨o, h1, h2, h3, h4, h5⟩ := shFit_ok N hfit
    rw [List.map_cons, h1] at A
    obtain ⟨_, _, rfl, -⟩ := A.wait_at H h2 h4; simp [Clean]
  · obtain ⟨o, h1, h2, h3, h4, h5⟩ := shFit_ok N hfit
    rw [List.map_singleton, h1] at A
    obtain ⟨_, rfl⟩ := A.commit_at H h2 h4; simp [Clean]
  · obtain ⟨b, o, h1, h2, h3, h4⟩ := glob (Option.some.inj hp).symm
    simp only [List.headD_cons] at h1
    rw [List.map_singleton, h1] at A
    obtain ⟨_, _, rfl, -⟩ := A.ld_global H (of_decide_eq_true hfit) h2 h3 h4; simp [Clean]
  · rename_i w ds _ a
    have hq := of_decide_eq_true hb
    have h1 := scaleT_eval H N
    obtain rfl := List.singleton_inj.1 hq.2
    rw [List.map_singleton, h1] at A
    obtain ⟨_, _, rfl, -⟩ := A.ld_generic H (b := .scales) (of_decide_eq_true hfit) (by rw [hq.1]; change _ ≤ 12; split_ifs <;> omega) (by omega) (by rw [hq.1]; exact H.multiple (b := .scales) (by decide) (by omega)); simp [Clean]
  · obtain ⟨b, o, h1, h2, h3, h4⟩ := glob (Option.some.inj hp).symm
    simp only [List.headD_cons] at h1
    rw [List.map_cons, h1] at A
    rw [A.st_global H h2 h3 h4]; simp [Clean]
  · obtain ⟨b, o, h1, h2, h3, h4⟩ := glob (Option.some.inj hp).symm
    simp only [List.headD_cons] at h1
    rw [List.map_cons, h1] at A
    obtain ⟨_, _, rfl, -⟩ := A.atom_global H (of_decide_eq_true hfit) h2 h4; simp [Clean]
  · obtain ⟨b, o, h1, h2, h3, h4⟩ := glob (Option.some.inj hp).symm
    simp only [List.headD_cons] at h1
    rw [List.map_cons, h1] at A
    obtain ⟨_, rfl⟩ := A.redAsync_global H (of_decide_eq_true hfit) h2 h4; simp [Clean]
  · simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true] at hfit
    obtain ⟨⟨rfl, rfl⟩, h5⟩ := hfit
    obtain ⟨b, o, h1, h2, h3, h4⟩ := glob (Option.some.inj hp).symm
    simp only [List.headD_cons] at h1
    rw [List.map_cons, h1] at A
    obtain ⟨_, _, _, rfl, -⟩ := A.spin_global H h5 h2 h4; simp [Clean]
  · cases p <;> first | cases hb; done | skip
    · obtain ⟨_, _, _, _, _, -, rfl⟩ := R; simp [Clean, tileRec]
    · obtain ⟨_, _, _, rfl⟩ := R; simp [Clean, storeRec]
    · obtain ⟨_, _, rfl⟩ := R; simp [Clean]
  · cases p <;> first | cases hb; done | skip
    · obtain ⟨_, _, _, _, _, -, rfl⟩ := R; simp [Clean, tileRec]
    · obtain ⟨_, _, _, rfl⟩ := R; simp [Clean, storeRec]
    · obtain ⟨_, _, rfl⟩ := R; simp [Clean]
  · cases hfit

theorem Item.stop_mem {t : Tag} {it : Item} (h : it ∈ t.log.items) (hs : it.stop = true) : it ∈ t.stops := List.mem_filter.2 ⟨h, hs⟩

/-- **Each line of a leg has a step.** -/
theorem Ways.can (hx : W.tag u j = some x) (hit : it ∈ x.1.log.items) (I : it.Is (S.prog.env u) (W.val u j) (lines it.pc) s) (hl : s.pc < (S.prog.env u).code.length) : ∃ r y, Valid (S.prog.env u) s r y := by
  by_contra hno
  have hn : Next (S.prog.env u) s _ _ := .inr (.error ⟨fun _ => 0, fun _ _ _ => none⟩ (List.getElem?_eq_getElem hl) fun r y h => hno ⟨r, y, h⟩)
  cases hs : it.stop with
  | false => exact W.clean hx hit hs I hn _ (List.mem_singleton_self _) (List.mem_singleton_self _)
  | true =>
    obtain ⟨-, y, ins, k, j', h⟩ := Item.meets_ok (X.setup u.1) ((x.1.stops_eq (W.tag_ok u hx)).2.2 it (Item.stop_mem hit hs)) I (W.coded u) hn ((W.val_low u hx rfl).trans (W.isW u)) (fun _ => by rw [W.val_low u hx rfl]; exact W.based u)
    rcases k with _ | k <;> rcases j' with _ | j' <;> simp [StepOut.fail] at h

/-- The meeting of a record is the one it begins with. -/
theorem meet_only {k : Job} {t : Thread k} {s s' : State} {y : Nat} {ord agree : Bool} {pre : List (List (Ev Loc))} {r r0 : StepOut Loc} (h1 : r.own = pre ++ r0.own) (h2 : pre = [] ∨ ∃ c, pre = [[.issue c]]) (M : Meets k t s s' y ord agree Sure r0)
    {l : Loc} {o : Offer} {ins : Offers} (h : Warp.MeetR r l o ins) : o.arg = y := by
  obtain ⟨st, hst, he⟩ := h.mem
  rw [h1] at hst
  rcases List.mem_append.1 hst with hst | hst
  · rcases h2 with rfl | ⟨c, rfl⟩
    · cases hst
    · rw [List.mem_singleton] at hst; subst hst; simp at he
  obtain ⟨-, ins', ⟨-, p, q, rest, rfl, hS⟩ | ⟨-, rfl⟩⟩ := M
  · rcases List.mem_append.1 hst with hst | hst
    · simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;> simp at he
      rw [he.2.1]
    · exact absurd he ((hS _ hst).1 _ _ _)
  · simp only [missed, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> simp at he
    rw [he.2.1]

/-- **No line fails** in an execution that has all that its threads did. -/
theorem Ways.no_fail (W : Ways X) (hall : ∀ v i, X.Here v i) {i : Nat} (hi : i < (X.all u).length) : Clean (X.all u)[i] := by
  have paid := fun (v : Threads S) (i : Nat) (hi : i ≤ (X.all v).length) => W.paid v i hi (hall v i)
  by_cases hne : (X.all u)[i] = ⟨[], []⟩
  · rw [hne]; simp [Clean]
  obtain ⟨j, x, it, hx, hit, rfl, I⟩ := W.item_of hi (paid u _ hi.le) hne
  cases hs : it.stop with
  | false => exact W.clean hx hit hs I (W.next u hi)
  | true =>
  have hm := Item.stop_mem hit hs
  have H : W.Stands u _ j x it := ⟨hx, hm, rfl, I, (x.1.site_at (W.tag_ok u hx) hm).1, Guide.count (W := W.toGuide) u hx (W.stops_lt u hx it hm).le hi.le (paid u _ hi.le)⟩
  obtain ⟨pre, r0, y, ord, agree, h1, h2, ⟨hy, hk⟩, M⟩ := H.record hi
  obtain ⟨ins, hf⟩ := M.first (X.setup u.1)
  have h0 : ownAt X.all u (W.base u j + it.o) pre.length 0 = some (.meet (meetOf u (W.st u (W.base u j + it.o)).meets) { site := (W.st u (W.base u j + it.o)).pc, arg := y } ins : Ev Loc) := by
    rw [Guide.own_rec (X := X) hi, h1, List.getElem?_append_right le_rfl, Nat.sub_self]; exact hf
  have all : ∀ (q : Fin 32) o, ins q = some o → o.site = (W.st u (W.base u j + it.o)).pc ∧ (agree = true → o.arg = y) := by
    intro q o ho
    obtain ⟨v, i', k', j', y', h3, -⟩ := (X.met u _ _ 0 _ _ ins h0 q o).1 ho
    have hi' : i' < (X.all v).length := by
      by_contra h; rw [ownAt, List.getElem?_eq_none (by omega)] at h3; cases h3
    rw [Guide.own_rec hi'] at h3
    obtain ⟨m, he⟩ := W.mate_of hi' ⟨k', j', h3⟩
    have hp' := paid v i' hi'.le
    refine ⟨(W.one_line m hi hi' (paid u _ hi.le) hp' ⟨_, 0, by rw [← Guide.own_rec (X := X) hi]; exact h0⟩ ⟨k', j', h3⟩ he.symm).1.symm, fun ha => ?_⟩
    obtain ⟨j2, x2, k1, it2, k2, rfl, k3, -, -, k4, k5⟩ := W.meets_in v hi' hp' ⟨k', j', h3⟩
    have H' : W.Stands v _ j2 x2 it2 := ⟨k1, k2, rfl, k3, k4, k5⟩
    obtain ⟨pre', r0', y2, ord', agree', h1', h2', ⟨hy', -⟩, M'⟩ := H'.record hi'
    rw [meet_only h1' h2' M' ⟨k', j', h3⟩, hy', hy]
    exact Guide.Stands.arg_alike m H H' he (hk ha)
  obtain ⟨-, ins', ⟨-, p, q, rest, rfl, hS⟩ | ⟨hno, rfl⟩⟩ := M
  · obtain rfl : ins' = ins := by simpa [met] using hf
    intro st hst hfa
    rw [h1] at hst
    rcases List.mem_append.1 hst with hst | hst
    · rcases h2 with rfl | ⟨c, rfl⟩
      · cases hst
      · rw [List.mem_singleton] at hst; subst hst; simp at hfa
    rcases List.mem_append.1 hst with hst | hst
    · simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;> simp at hfa
    · refine (hS _ hst).2.1 (fun q' => ?_) hfa
      have h5 : ownAt X.all u (W.base u j + it.o) (pre.length + 1) 0 = some (.acc ⟨[meetOf u (W.st u (W.base u j + it.o)).meets], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) q⟩ : Ev Loc) := by
        rw [Guide.own_rec (X := X) hi, h1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
      obtain ⟨e, he⟩ := Guide.own_ev (hall _ _) h5
      obtain ⟨o', h6, -⟩ := X.all_offered h0 he q'
      rw [h6]; rfl
  · obtain rfl : ins' = ins := by simpa [missed] using hf
    refine (hno ⟨List.all_eq_true.2 fun q _ => ?_, fun ha => List.all_eq_true.2 fun q _ => ?_⟩).elim
    · cases h : ins' q with
      | none => rfl
      | some o => simpa using (all q o h).1
    · cases h : ins' q with
      | none => rfl
      | some o => simpa using (all q o h).2 ha
end
end Lachesis.MegaMhc
