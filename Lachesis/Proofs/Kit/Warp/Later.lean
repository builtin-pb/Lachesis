import Proofs.Kit.Warp.Lanes
import Proofs.Kit.Ordinary

/-!
# Warp meetings past a failed line (D-UB)

A lane numbers its warp meetings by its count (`TState.meets`, `Env.meet`), over every membermask. A record's meetings are at the count, and the
count after it is one more exactly where it has one, whether its line failed or not (`next_meets`). So the count follows
from the records (`meets_eq`), a lane's runs meet below its count where it stopped, and what it issues later meets at that
count or above (`later_meets`). The stuck lane with the lowest count therefore meets, in its run, only records of the
other lanes' runs (`Stuck.prefix_meetings`): its ordinary proof reads no later effect at its meetings.
-/

namespace Lachesis.Warp

open Lachesis Lachesis.Front Lachesis.Prog

variable {L : Type} {env : Env Reg L}

/-- A record of a list has its meetings in the list's. -/
theorem meetIn_of_mem {l : L} {o : Offer} {ins : Offers} :
    ∀ {rs : List (StepOut L)} {r : StepOut L}, r ∈ rs → MeetR r l o ins → MeetIn rs l o ins
  | _ :: _, _, .head _, h => .inl h
  | _ :: _, _, .tail _ hm, h => .inr (meetIn_of_mem hm h)

variable [DecidableEq L]

/-- **The events of a line that fails** are its record's, and the failure, which is alone in its stage. -/
theorem fail_at {r : StepOut L} {k j : Nat} {e : Ev L} : (r.fail.own[k]?).bind (·[j]?) = some e ↔
    (r.own[k]?).bind (·[j]?) = some e ∨ k = r.own.length ∧ j = 0 ∧ e = .fail := by
  rcases lt_trichotomy k r.own.length with h | rfl | h
  · simp [StepOut.fail, List.getElem?_append_left h, h.ne]
  · cases j <;> simp [StepOut.fail, eq_comm]
  · simp [StepOut.fail, List.getElem?_eq_none, h.le, h.ne', Nat.succ_le_of_lt h]

open Classical in
/-- **A record's meetings are at the lane's count**, under a membermask that names it, and it counts them as one, past a line that fails too. -/
theorem next_meets {s s' : TState Reg} {r : StepOut L} (h : Next env s r s') :
    s'.meets = s.meets + (if ∃ l o ins, MeetR r l o ins then 1 else 0) ∧
      ∀ l o ins, MeetR r l o ins → ∃ μ, μ.testBit env.lane ∧ l = env.meet μ s.meets := by
  have valid {a b : TState Reg} {q : StepOut L} (hv : Valid env a q b) :
      b.meets = a.meets + (if ∃ l o ins, MeetR q l o ins then 1 else 0) ∧
        ∀ l o ins, MeetR q l o ins → ∃ μ, μ.testBit env.lane ∧ l = env.meet μ a.meets := by
    obtain ⟨g, i, -, hF⟩ := stepFacts hv
    refine ⟨hF.meets.trans ?_, fun l o ins h => ⟨_, (hF.meet l o ins h).2.2.2.2.2, (hF.meet l o ins h).2.2.1⟩⟩
    congr 2
    exact propext ⟨fun h => ⟨_, hF.fires h.1 h.2⟩, fun ⟨l, o, ins, h⟩ => ⟨(hF.meet l o ins h).2.1, (hF.meet l o ins h).1⟩⟩
  have at_ {q : StepOut L} {l o ins} : MeetR q.fail l o ins ↔ MeetR q l o ins := by simp [MeetR, fail_at]
  rcases h with hv | hf
  · exact valid hv
  cases hf with
  | error => simp only [at_]; simp [MeetR, TState.past]
  | @unset _ _ _ b full _ _ _ _ does _ =>
    simp only [at_]
    exact valid (a := { s with regs := full }) (b := b) does

/-- **The count follows from the records**: two lanes that issue the same from one count end at one. -/
theorem meets_eq {env' : Env Reg L} : ∀ {rs : List (StepOut L)} {a a' z z' : TState Reg}, Issues env a rs z →
    Issues env' a' rs z' → a.meets = a'.meets → z.meets = z'.meets
  | [], _, _, _, _, h, h', e => by cases h; cases h'; exact e
  | _ :: _, _, _, _, _, ⟨_, hv, h⟩, ⟨_, hv', h'⟩, e =>
    meets_eq h h' (by rw [(next_meets hv).1, (next_meets hv').1, e])

/-- **Meetings past failed lines are at later counts**: along what a thread issues the count never falls, and each meeting
lies between the first state's count and the last's. -/
theorem later_meets : ∀ {rs : List (StepOut L)} {a z : TState Reg}, Issues env a rs z →
      a.meets ≤ z.meets ∧ ∀ l o ins, MeetIn rs l o ins → ∃ μ m, a.meets ≤ m ∧ m < z.meets ∧ l = env.meet μ m
  | [], a, z, h => by cases h; exact ⟨le_rfl, fun _ _ _ h => h.elim⟩
  | r :: rs, a, z, ⟨b, hv, h⟩ => by
    obtain ⟨hle, hin⟩ := later_meets h
    obtain ⟨h1, h2⟩ := next_meets hv
    refine ⟨by omega, fun l o ins hm => ?_⟩
    rcases hm with hm | hm
    · rw [ite_eq_left ⟨l, o, ins, hm⟩] at h1
      obtain ⟨μ, -, rfl⟩ := h2 l o ins hm
      exact ⟨μ, _, le_rfl, by omega, rfl⟩
    · obtain ⟨μ, m, hm1, hm2, rfl⟩ := hin l o ins hm
      exact ⟨μ, m, by omega, hm2, rfl⟩

variable {Th Cta Clu : Type} [Inhabited Cta] {host : HostProgram Clu L} {P : Prog Th Cta Clu L Reg host}

/-- **The lowest stuck lane meets only runs**: where some run is stuck and the records issued (`hl`) extend the runs
(`hb`, `Prog.Undefined.first`), a stuck lane of the lowest count meets in its run no record past another lane's run, as
long as one instance word is one count (`hmeet`, as a launch's `Env.meet`). -/
theorem _root_.Lachesis.Prog.Stuck.prefix_meetings {pre rs : Th → List (StepOut L)} (hst : P.Stuck pre)
    (hl : ∀ t, Later (P.env t) (P.env t).start (rs t))
    (hb : ∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail ∧
      (tail = [] ∨ Past (P.env t) (pre t) s tail) ∧
      ∀ r ∈ (pre t).dropLast, r.fails = false)
    (hmeet : ∀ t u μ μ' m m', (P.env t).meet μ m = (P.env u).meet μ' m' → m = m') :
    ∃ t s, Run (P.env t) (P.env t).start (pre t) s ∧ Halt (P.env t) (pre t) s ∧
      ∀ i k j l x ins, ownAt pre t i k j = some (.meet l x ins) →
        ∀ u i' k' j' y ins', ownAt rs u i' k' j' = some (.meet l y ins') → i' < (pre u).length := by
  classical
  have hex : ∃ n t s, Run (P.env t) (P.env t).start (pre t) s ∧ Halt (P.env t) (pre t) s ∧
      s.meets = n := by
    obtain ⟨t, s, hr, hn⟩ := hst
    exact ⟨_, t, s, hr, hn, rfl⟩
  obtain ⟨t, s, hr, hn, hc⟩ := Nat.find_spec hex
  refine ⟨t, s, hr, hn, fun i k j l x ins h u i' k' j' y ins' h' => ?_⟩
  obtain ⟨r, hr', hk⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨μ, m, -, hm, rfl⟩ := (later_meets hr.issues).2 l x ins (meetIn_of_mem (List.mem_of_getElem? hr') ⟨k, j, hk⟩)
  refine Nat.lt_of_not_le fun hge => ?_
  obtain ⟨su, tail, hru, he, ht, -⟩ := hb u
  obtain ⟨r', hr'', hk'⟩ := Option.bind_eq_some_iff.1 h'
  rw [he, List.getElem?_append_right hge] at hr''
  have hnu := (ht.resolve_left (by rintro rfl; simp at hr'')).halt
  obtain ⟨z, hz⟩ := hl u
  obtain ⟨v, h1, h2⟩ := RunBy.split (he ▸ hz)
  obtain ⟨μ', m', hm', -, heq⟩ := (later_meets h2).2 _ y ins' (meetIn_of_mem (List.mem_of_getElem? hr'') ⟨k', j', hk'⟩)
  have hmin := Nat.find_min' hex ⟨u, su, hru, hnu, rfl⟩
  have := meets_eq h1 hru.issues rfl
  have := hmeet t u μ μ' m m' heq
  omega

#print axioms Lachesis.Prog.Stuck.prefix_meetings

end Lachesis.Warp
