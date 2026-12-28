import Kernels.GemmFp4.Inbound

/-! # In the checked prefix only the allocation can write the address word -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000
variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u j : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem decoded_writes (ℓ : KLaunch) (rank tid z i k : Nat) (x : Nat → Nat) :
    Static.lines (fun p gi => (mute gi.2 || !(mute (call ℓ rank tid z i k x p))) &&
      match gi.2 with | .alloc .. => p == 646 | _ => true) 0 text.program.body = true := by by_reduction

private theorem clear_of {o len : Nat} (end_ : o + len ≤ 228352) (gap : o + len ≤ 104 ∨ 108 ≤ o) (al : o % 8 = 0) : clear o len := by
  rw [clear,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨⟨decide_eq_true end_,gap.imp decide_eq_true decide_eq_true⟩,beq_iff_eq.mpr al⟩

private theorem slab {i n : Nat} {xs : List Nat} {x : Nat → Nat}
    (h : Contract ℓ text.program) (hi : i < 4) (hn : n < 4) (four : xs.length = 4)
    (hj : j < 4) (run : Took Eₜ s (keep (rank t) t.2.val i n xs x) r z) (hit : Touch r (word' u j) true) : False := by
  have tid := t.2.isLt; have := h.threads
  have small : n ^^^ (t.2.val / 2 % 4) < 4 := Nat.xor_lt_two_pow (n := 2) hn (Nat.mod_lt _ (by decide))
  apply h.aside (a := .imm _) (q := rank t) rfl rfl .own _ hj run hit
  apply clear_of <;> simp only [stagedAt,List.length_map,four] <;> omega

private theorem only_alloc (h : Contract ℓ text.program) {i k p : Nat} {x : Nat → Nat}
    (hj : j < 4) (run : Took Eₜ s (call ℓ (rank t) t.2.val (pair t) i k x p) r z)
    (writes : mute (call ℓ (rank t) t.2.val (pair t) i k x p) = false) (hit : Touch r (word' u j) true) :
    p = 646 := by
  have maps := h.maps'
  have five (m : Nat) : m % 5 < 5 := Nat.mod_lt _ (by decide)
  have four : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have rk := rank_lt t
  have aimed {i : Instr Reg} {w : Win} {q o v : Nat} (run : Took Eₜ s i r z)
      (ai : aims i = some (w,.imm (place q o),8)) (n : Names t w q v) (c : clear o 8) : False :=
    h.aside ai rfl n c hj run hit
  by_contra ne
  revert run writes
  by_lines intro run writes; try contradiction
  all_goals try first
    | exact aimed run rfl .own (by decide)
    | exact aimed run rfl .own (by apply clear_of <;> unfold full' <;> omega)
    | exact aimed run rfl (.pair _ (by omega)) (by decide)
    | exact aimed run rfl (.pair _ (by omega)) (by apply clear_of <;> (first | unfold empty' | unfold accFull | unfold full') <;> omega)
    | exact slab h four (by decide) rfl hj run hit
  · exact h.inbound (t := t) (five _) (by unfold bufA; omega) maps.1 (numbers_lays (by unfold place bufA; omega)) hj run hit
  · exact h.inbound (t := t) (five _) (by unfold bufB; omega) maps.2.1 (numbers_lays (by unfold place bufB; omega)) hj run hit
  · exact h.inbound (t := t) (five _) (by unfold bufSA; omega) maps.2.2.1 (factors_lays (by unfold place bufSA; omega)) hj run hit
  · exact h.inbound (t := t) (five _) (by unfold bufSB; omega) maps.2.2.2.1 (factors_lays (by unfold place bufSB; omega)) hj run hit
  · exact h.inbound (t := t) (five _) (by unfold bufSB; omega) maps.2.2.2.1 (factors_lays (by unfold place bufSB; omega)) hj run hit

theorem hand_line (step : Valid Eₜ s r z) (hit : Touch r (.hand u) true) : s.pc = 646 := by
  obtain ⟨g,a,n,site⟩ := hit.source step
  have ok := Static.lines.get (decoded_writes ℓ 0 0 0 0 0 id) site
  rw [Nat.zero_add] at ok
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2

/-- For each relevant write, recover the instruction with the actual operands of the call. -/
theorem allocation (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    {issued : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hi : (ℓ.prog text.program).Issued issued) {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop) (ad : X.Admitted)
    {i : Nat} (limit : i ≤ stop t) (read : (issued t)[i]? = some r)
    (hit : Touch r (.hand u) true ∨ ∃ j < 4, Touch r (word' u j) true) :
    ∃ s z, Took Eₜ s (.alloc (.imm (place (rank t) hand)) (.imm 512)) r z := by
  have alloc {s z : State} {c : Slot} (v : Valid Eₜ s r z) (at_ : c.At Eₜ s)
      (run : Took Eₜ s (callAt t c.spot (data s)) r z) :
      ∃ s z, Took Eₜ s (.alloc (.imm (place (rank t) hand)) (.imm 512)) r z := by
    have pc : c.spot.pc = 646 := by
      rcases hit with hand|⟨j,hj,word⟩
      · exact at_.1.symm.trans (hand_line v hand)
      obtain ⟨g,b,site,open'⟩ := word.source v rfl
      apply only_alloc h hj run _ word
      have here : s.pc = c.spot.pc := at_.1
      rw [here] at site
      have ck := Static.lines.get (decoded_writes ℓ (rank t) t.2.val (pair t) c.spot.i
        (stepAt (role t true) ℓ c.spot) (data s)) site
      rw [Nat.zero_add] at ck
      have := (Bool.and_eq_true_iff.mp ck).1
      simpa only [open',Bool.false_or,Bool.not_eq_true'] using this
    unfold callAt at run
    rw [pc] at run
    exact ⟨_,_,run⟩
  obtain ⟨ps,tail,x,eq,early,ans,split⟩ := before h a hi hx ad t
  rw [eq] at read
  by_cases lt : i < ps.length
  · rw [List.getElem?_append_left lt] at read
    obtain ⟨c,_,at_,_,took⟩ := prior_slot h a ans lt read
    rcases took with ⟨_,rfl⟩|run
    · simp [Touch] at hit
    exact alloc (x.step read) at_ run
  rw [List.getElem?_append_right (by omega)] at read
  rcases split with rfl | ⟨q,rest,b,y,rfl,site,v,more⟩
  · simp at read
  cases sub : i - ps.length with
  | zero =>
    rw [sub] at read
    cases read
    obtain ⟨c,hit',at_⟩ := next_slot h a ans v
    rcases tape_call h a (List.mem_of_getElem? hit') with no|yes
    · have none' := at_.2
      simp only [no] at none'
      have eq := none'.2 _ _ v
      simp [eq,Touch] at hit
    apply alloc v at_
    have hi := yes (x.st ps.length)
    obtain ⟨_,op,hm⟩ := Option.bind_eq_some_iff.mp hi
    have line := at_.2
    simp only [op] at line
    obtain ⟨_,_,_,e,iff⟩ := line
    obtain rfl := Option.some.inj (hm.symm.trans e)
    exact (iff _ _).mp v
  | succ j =>
    have gate := site.resolve_right (by omega)
    obtain ⟨ne,pc,fit,_⟩ := reached_gate h a early ans gate v
    rw [sub,List.getElem?_cons_succ] at read
    obtain rfl|⟨q,s,z,past,v',tag⟩ := (past_start ne pc fit gate v).record h more read
    · simp [Touch,StepOut.fail] at hit
    have lift {l} (h : Touch r l true) : Touch q l true := by
      rcases tag with rfl|rfl
      · exact h
      exact h.before_fail
    rcases hit with hand|⟨j,hj,word⟩
    · obtain ⟨_,_,at_,_⟩ := stepFacts v'
      exact ((past.address h at_).2.2.1 (hand_line v' (lift hand))).elim
    exact (past.misses h v' hj (lift word)).elim

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.allocation
