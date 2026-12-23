import Proofs.Snapshot.Fp4Gemm.StallHead

/-! # A stopped launch has a tale

No thread stops before the third round of the cluster barrier (`third`). So the plain stores done past a stop are those a
thread makes past its gate, and with the loads of Tensor Memory's address known every record is its slot's (`Halt.tale`). -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

/-- Between the third round and the gate a thread calls only for `alpha` and the allocation. -/
theorem Role.Ok.between {r : Role} (ok : r.Ok) : (r.legs.head.log.all fun a =>
    a.op.isNone || decide (a.pc ≤ 157) || decide (r.gate ≤ a.pc) || a.pc == 643) = true := by by_roles ok
theorem alpha_plain : Trace.meeting program.body 157 = false := by by_computation

variable {ℓ : KLaunch}

theorem gate_line (t : Thread ℓ) : (role t true).gate = if kind t = 5 then 125 else if kind t = 4 then 378 else 644 := rfl

theorem gate_loads (t : Thread ℓ) : gate t < loads t := by
  rw [gate,loads,gate_line,Spot.lt_def]; dsimp only
  split_ifs <;> omega

namespace Halt
variable {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  (H : Halt C v live wins) {t s : Thread ℓ} {i j k m q : Nat} {r r' : StepOut Loc} {c : Slot} {p : Spot}
include H

theorem heard : Heard v live where
  le t := (H.cut t).bound
  whole _ _ lt _ _ _ at_ := H.event lt at_
  came _ _ lt _ _ _ _ row met _ _ _ _ _ row' met' := H.came lt row met row' met'
  source _ _ lt _ _ _ at_ _ _ := H.source lt at_

/-- The records before the loads of the address are their slots'. -/
theorem early_good (lt : m < live t) (hc : (tape t (wins t))[m]? = some c) (before : c.spot < loads t) : c.Good (v.run t) m :=
  H.heard.early H.reckoned H.host H.won (steps_all H.reckoned H.host) (fetches_all v H.reckoned H.host) t m c lt (.inl before) hc

theorem early_prior (hc : (tape t (wins t))[live t]? = some c) (before : c.spot < loads t) : Told v wins t (live t) := fun m lt a ha =>
  H.early_good lt ha (Spot.trans ((sorted_index (tape_sorted t (wins t)) ha hc).1.mpr lt) before)

/-- **No thread stops before the third round has passed.** -/
theorem third {n : Nat} (wait : C.Waiting t (live t)) (hc : (tape t (wins t))[live t]? = some c) (spot : c.spot = ⟨0,0,0,0,n⟩) : 156 < n := by
  induction n using Nat.strong_induction_on generalizing t c with
  | _ n ih =>
  by_contra! low
  have near (s : Thread ℓ) {b : Spot} (lt : b < c.spot) : b < loads s := by
    refine Spot.trans lt ?_
    rw [spot,loads,Spot.lt_def]; dsimp only; split_ifs <;> omega
  have here : c.spot < loads t := by rw [spot,loads,Spot.lt_def]; dsimp only; split_ifs <;> omega
  have pr := H.early_prior hc here
  have close {s : Thread ℓ} {a : Slot} (wait : C.Waiting s (live s)) (ha : (tape s (wins s))[live s]? = some a) (lt : a.spot < c.spot) : False := by
    have part : a.spot.part = 0 := by rw [spot,Spot.lt_def] at lt; dsimp only at lt; omega
    obtain ⟨b,_,flat,_⟩ := head_slot (List.mem_of_getElem? ha) part
    rw [spot,flat,Spot.lt_def] at lt
    dsimp only at lt
    have := ih b.pc (by omega) wait ha flat
    omega
  have warp (join : C.Joining t (live t)) : False := by
    obtain ⟨s,_,w,a,ha,lt⟩ := H.lane_behind join hc fun s _ _ _ hm _ ha lt => H.early_good hm ha (near s lt)
    exact close w ha lt
  rcases H.sorts wait with join | line
  · exact warp join
  rw [(H.at_ hc pr).1,spot] at line
  have : n = 98 ∨ n = 116 ∨ n = 156 := by
    simp only [moreLines,asks,quietLines,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at line
    omega
  rcases H.round_behind wait hc (by simpa [spot] using this) fun s _ _ hm _ ha lt => H.early_good hm ha (near s lt) with join | ⟨_,s,_,w,a,ha,lt⟩
  · exact warp join
  · exact close w ha lt

/-- The plain stores done past a stop. -/
theorem stray (strays : Strays ℓ) (e : {e // C.D e}) (t : Thread ℓ) (m : Nat) (l : Loc) (pos : (v.name e).record = some (t,m)) (past : live t < m)
    (writes : C.H.Writes e) (at_ : C.H.In e l) : ∃ o, 1024 ≤ o ∧ o < 33792 ∧ l = octet t.1.val o := by
  obtain ⟨thread,obj⟩ := (H.near e t m pos).resolve_left (by omega)
  have len := v.index.record pos
  have wait := H.waits (past.trans len)
  obtain ⟨g,cg,hg,spot,_,_⟩ := gate_at H.host t (wins t)
  have low (m : Nat) (le : m ≤ g) (a : Slot) (ha : (tape t (wins t))[m]? = some a) : a.spot < loads t := by
    rcases le.eq_or_lt with rfl | lt
    · rw [Option.some.inj (ha.symm.trans hg),spot]; exact gate_loads t
    · exact Spot.trans ((sorted_index (tape_sorted t (wins t)) ha hg).1.mpr lt) (spot ▸ gate_loads t)
  rcases Nat.lt_or_ge (live t) g with lt | ge
  swap
  · exact strays v (wins t) t g m cg hg spot (fun m' lt a ha => H.early_good (by omega) ha (low m' lt.le a ha)) (by omega) e l pos thread obj writes at_
  exfalso
  have hc := List.getElem?_eq_getElem (l := tape t (wins t)) (i := live t) (by have := (List.getElem?_eq_some_iff.mp hg).1; omega)
  generalize (tape t (wins t))[live t]'_ = c at hc
  have pr := H.early_prior hc (low _ lt.le c hc)
  have before := (sorted_index (tape_sorted t (wins t)) hc hg).1.mpr lt
  have part : c.spot.part = 0 := by rw [spot,gate,Spot.lt_def] at before; dsimp only at before; omega
  obtain ⟨a,ha,flat,op⟩ := head_slot (List.mem_of_getElem? hc) part
  have late := H.third wait hc flat
  obtain ⟨c',r,hc',some',row,blocks,pc,run⟩ := H.slot wait pr
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have line := List.all_eq_true.mp (Host.kind_role t (wins t)).between a ha
  have gates : (role t (wins t)).gate = (role t true).gate := rfl
  rw [spot,flat,gate,Spot.lt_def] at before
  dsimp only at before
  simp only [Bool.or_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq,beq_iff_eq,← op,gates] at line
  have apc : c.spot.pc = a.pc := by rw [flat]
  have here : a.pc = 157 ∨ a.pc = 643 := by
    rcases line with ((none' | low) | high) | eq
    · rw [none'] at some'; cases some'
    · exact .inl (by omega)
    · omega
    · exact .inr eq
  rcases here with here | here
  · rcases H.sorts wait with join | line
    · have := join.meets
      rw [← H.actual,pc,apc,here,alpha_plain] at this; cases this
    · rw [pc,apc,here] at line; exact absurd line (by decide)
  have e₀ : callAt t c.spot (data ((v.run t).st (live t))) = .alloc (.imm (place (rank t) hand)) (.imm 512) := by rw [callAt,flat,here]; rfl
  rw [e₀] at run
  obtain ⟨ok,next,_⟩ := heads rfl run (H.clean le_rfl) blocks
  have pc' : ((v.run t).st (live t+1)).pc = 644 := by rw [next,pc,apc,here]
  have row' := List.getElem?_eq_getElem (l := C.runs t) (i := live t+1) (by omega)
  generalize (C.runs t)[live t+1]'_ = r' at row'
  have valid := H.valid row'
  have bar : Took ((ℓ.prog program).env t) ((v.run t).st (live t+1)) (.bar (.imm 2) (.imm 160) .sync) r' ((v.run t).st (live t+1+1)) := by
    unfold Valid at valid
    rw [pc',show ((ℓ.prog program).env t).code[644]? = _ from site644] at valid
    exact ((post_of_step valid).resolve_right fun h => by simp [Guard.eval] at h).2
  obtain ⟨t₀,rk,k',x₀,ev⟩ := thread
  obtain ⟨i',j',eq,name,occ⟩ := Prog.own_name v.index.atName ev
  rw [name] at pos
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos).symm
  cases eq
  /- No event of the barrier's record is a plain store, whether its meeting failed or not, and none past it is done. -/
  have shapes : (∃ mt u w, r' = ⟨syncEvs ((ℓ.prog program).env t) ((v.run t).st (live t+1)) 2 false mt ++ barEvs (.bar t.1.val 2) (160,none) 0 160
      (weight ((ℓ.prog program).env t)) true u w,[]⟩) ∨
      ((v.run t).st (live t+1+1)).fault = true ∧ ∃ x ins, r' = ⟨[[meetEv ((ℓ.prog program).env t) ((v.run t).st (live t+1)) x ins]],[]⟩ := by
    rcases heads_or rfl bar ok with ⟨good,_⟩ | bad
    · obtain ⟨mt,u,w,shape,_⟩ := Shape.barrier good (id := 2) rfl rfl bar
      exact .inl ⟨mt,u,w,shape⟩
    · exact .inr bad
  obtain rfl | lt := (show m = live t+1 ∨ live t+1 < m by omega)
  · rw [ownAt,row',Option.bind_some] at occ
    rw [Exec.obj,Exec.acc?,ev] at obj
    rw [Exec.Writes,Exec.acc?,ev] at writes
    rcases shapes with ⟨mt,u,w,rfl⟩ | ⟨_,x,ins,rfl⟩ <;> rcases k' with _|_|_|_|k' <;> rcases j' with _|_|j' <;>
      simp [syncEvs,meetEv,barEvs] at occ <;> subst occ <;> simp [Op.obj,Op.writes,Op.mapR,Upd.obj] at obj writes
  rcases shapes with ⟨mt,u,w,shape⟩ | ⟨bad,_⟩
  · obtain ⟨q,_,evq⟩ := v.index.acquire ev lt row' (q := 3) (by rw [shape]; rfl) rfl rfl
    have := H.past (.object evq (by rw [Exec.obj,Exec.acc?,evq]; rfl) (by rw [Exec.Reads,Exec.acc?,evq]; rfl))
    omega
  · have last := (C.tape t).fault_last (i := live t+1+1) (by omega) (by rw [← H.actual]; exact bad)
    omega

/-- **The tale of a stopped launch.** -/
theorem tale (strays : Strays ℓ) (zero : Reach v live → Zero v live wins) : Tale v live wins :=
  (H.reach (H.stray strays)).tale H.reckoned H.host H.won H.picks (zero (H.reach (H.stray strays)))

end Halt
end Lachesis.Fp4
