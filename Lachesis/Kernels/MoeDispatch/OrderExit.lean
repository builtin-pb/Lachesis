import Kernels.MoeDispatch.History

/-! # A launch has ended only when every thread has exited

The six texts have no cancellation and no guarded exit. Hence even among the records of a thread allowed to go on past failure, an exit is its last record and the only event there. It brings along all earlier events in the admitted part of a stall. -/

namespace Lachesis.Dispatch
open Front Exec

/-- Split the thread at a record, retaining both the prefix and the tail (as in MegaMoeEightGpus). -/
theorem issues_at {R L : Type} [DecidableEq R] {env : Env R L} {z : TState R} :
    ∀ {rs s}, Issues env s rs z → ∀ {n : Nat} {r}, rs[n]? = some r →
    ∃ a b, Issues env s (rs.take n) a ∧ Next env a r b ∧ Issues env b (rs.drop (n + 1)) z
  | [], _, _, _, _, h => by simp at h
  | _ :: _, s, ⟨v, hs, hz⟩, 0, _, h => by cases h; exact ⟨s, v, rfl, hs, hz⟩
  | _ :: _, _, ⟨v, hs, hz⟩, n+1, _, h => by
    obtain ⟨a, b, ha, hab, hb⟩ := issues_at hz (by simpa using h)
    exact ⟨a, b, ⟨v, hs, ha⟩, hab, hb⟩

namespace History
variable {S : Launches} {C : Calls} (H : History S C)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem direct_text : ∀ d ∈ programs,
    d.body.all (fun p => match p.2 with
      | .tryCancel .. => false | .exit => p.1.isNone | _ => true) = true := by
  decide +kernel

include H in
private theorem direct (t : S.Thread) :
    (S.prog.env t).NoCancel ∧ ∀ g, (g, Instr.exit) ∈ (S.prog.env t).code → g = none := by
  obtain ⟨κ,c,u⟩ := t
  have hk := (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1
  have check : (S.prog.env ⟨κ,c,u⟩).code.all (fun p => match p.2 with
      | .tryCancel .. => false | .exit => p.1.isNone | _ => true) = true := by
    simp only [Launches.prog]
    split
    · exact direct_text _ hk
    · simp only [startAfter, List.all_append]
      rw [Bool.and_eq_true]
      exact ⟨direct_text _ hk, rfl⟩
  exact ⟨fun _ _ _ _ h => Bool.false_ne_true (List.all_eq_true.mp check _ h),
    fun _ h => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp check _ h)⟩

include H in
theorem no_cancel (t : S.Thread) : (S.prog.env t).NoCancel := (H.direct t).1

private theorem kind {R L : Type} [DecidableEq R] {env : Env R L} {s z : TState R} {r : StepOut L}
    (hn : env.NoCancel) (hu : ∀ g, (g, Instr.exit) ∈ env.code → g = none) (h : Next env s r z) :
    r.Common ∨ r = ⟨[[.exit]],[]⟩ ∧ Exited env z := by
  have regular {i g} (line : env.code[s.pc]? = some (g,i)) (ne : i ≠ .exit)
      {v b : TState R} {q : StepOut L} (pc : v.pc = s.pc) (step : Valid env v q b) : q.Common := by
    unfold Valid at step
    rw [pc,line] at step
    obtain ⟨_,_,hs⟩ := step
    exact step_common (fun a mb cm he => hn g a mb cm (he ▸ List.mem_of_getElem? line)) ne hs
  rcases h with h | h
  · cases hc : env.code[s.pc]? with
    | none => exact (Exited.no_valid hc _ _ h).elim
    | some p =>
      obtain ⟨g,i⟩ := p
      by_cases he : i = .exit
      · subst i
        obtain rfl := hu _ (List.mem_of_getElem? hc)
        obtain ⟨a,rfl⟩ := valid_exit hc h
        exact .inr ⟨a,by simp [Exited]⟩
      · exact .inl (regular hc he rfl h)
  · left
    cases h with
    | error => exact StepOut.Common.fail (by simp [StepOut.Common])
    | @unset g i r b full regs line stuck _ step _ =>
      by_cases he : i = .exit
      · subst i
        obtain rfl := hu _ (List.mem_of_getElem? line)
        refine (stuck ⟨[[.exit]],[]⟩ {s with pc := env.code.length} ?_).elim
        unfold Valid
        rw [line]
        exact ⟨⟨fun _ => .leftover, fun _ _ => .leftover, fun _ => none⟩, ⟨fun _ => 0, fun _ _ _ => none⟩, rfl⟩
      · exact (regular line he (v := {s with regs := full}) rfl step).fail

private theorem record {R L : Type} [DecidableEq R] {env : Env R L} {z : TState R}
    (hn : env.NoCancel) (hu : ∀ g, (g, Instr.exit) ∈ env.code → g = none)
    {rs s} (hz : Issues env s rs z) {i : Nat} {r} (hi : rs[i]? = some r) :
    r.Common ∨ r = ⟨[[.exit]],[]⟩ ∧ rs.length = i+1 ∧ Exited env z := by
  obtain ⟨_,b,_,h,rest⟩ := issues_at hz hi
  rcases kind hn hu h with c | ⟨hr,ex⟩
  · exact .inl c
  right
  cases hd : rs.drop (i+1) with
  | nil =>
    rw [hd] at rest
    have endlen := congrArg List.length hd
    rw [List.length_drop, List.length_nil] at endlen
    have := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨hr,by omega,(show z = b from rest) ▸ ex⟩
  | cons =>
    rw [hd] at rest
    obtain ⟨_,n,_⟩ := rest
    rcases n with a | b
    · exact (ex.no_valid _ _ a).elim
    · cases b <;> simp_all [Exited]

theorem no_request {a : H.E} {t q k r} : H.X.ev a ≠ .own t q k (.issue (.tryCancel r)) := by
  intro ha
  obtain ⟨m, j, rfl, hm⟩ := H.own ha
  simp only [ownAt, Option.bind_eq_some_iff] at hm
  obtain ⟨rec, hr, st, hs, hj⟩ := hm
  obtain ⟨z, hz⟩ := H.issued.1 t
  obtain ⟨hn,hu⟩ := H.direct t
  rcases record hn hu hz hr with c | ⟨rfl,_⟩
  · simpa using c _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj)
  · cases k <;> simp at hs
    subst st
    cases j <;> simp at hj

theorem exit_of_ended {t : S.Thread} {D : H.E → Prop} (h : H.X.Ended D t) :
    ∃ q k e, D e ∧ H.X.ev e = .own t q k .exit := by
  obtain ⟨e, hd, ⟨q, k, he⟩ | ⟨_, _, _, _, he, _⟩⟩ := h
  · exact ⟨q, k, e, hd, he⟩
  · exact (H.no_request he).elim

theorem exited {w : H.E} {t : S.Thread} (h : H.X.WaitsFor w t) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨q,k,e,_,he⟩ := H.exit_of_ended (H.ok.gridsEnded.1 _ _ h)
  exact ⟨q,k,e,he⟩

theorem exit_pos {t : S.Thread} {e : H.E} {q k} (he : H.X.ev e = .own t q k .exit) :
    ∃ n, q = (t,n) ∧ (H.runs t)[n]? = some ⟨[[.exit]],[]⟩ ∧ (H.runs t).length = n+1 ∧ k = 0 ∧
      ∀ {z}, Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z → Exited (S.prog.env t) z := by
  obtain ⟨n,j,rfl,h⟩ := H.own he
  obtain ⟨r,hr,ho⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨hn,hu⟩ := H.direct t
  have c : ¬r.Common := fun h => Bool.noConfusion (h _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj))
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨rfl,len,_⟩ := (record hn hu hz hr).resolve_left c
  cases k <;> simp at hs
  exact ⟨n,rfl,hr,len,rfl,fun hz => ((record hn hu hz hr).resolve_left c).2.2⟩

theorem exit_last {t : S.Thread} {e : H.E} {q k} (he : H.X.ev e = .own t q k .exit) :
    H.Present t ∧ ∀ {z}, Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z →
      Exited (S.prog.env t) z := by
  obtain ⟨n,rfl,hr,len,rfl,ex⟩ := H.exit_pos he
  refine ⟨?_,@ex⟩
  intro i s l x hx
  rcases Nat.lt_or_ge i n with lt|ge
  · exact H.earlier he (.inl lt) hx
  obtain ⟨v,hv,hx⟩ := Option.bind_eq_some_iff.mp hx
  have := (List.getElem?_eq_some_iff.mp hv).1
  obtain rfl : i = n := by omega
  rw [hr] at hv
  cases hv
  cases s <;> cases l <;> simp at hx
  subst x
  exact ⟨e,he⟩

end History
end Lachesis.Dispatch
