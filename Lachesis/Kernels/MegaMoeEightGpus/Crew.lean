import Kernels.MegaMoeEightGpus.Paired
import Proofs.Kit.Warp.Valid
import Proofs.Kit.Warp.Arrivals

/-! # The lanes at a meeting's word

`Proofs/Kit/Warp` counts them for one launch whose blocks are alone; here its lemmas are of one launch `K` among a program's and rest on `Paired.foot`. What another launch does is at none of `K`'s own places (`whose`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

theorem Job.th_inj (K : Job) {t u : Thread K} (h : K.th t = K.th u) : t = u := eq_of_heq (Sigma.mk.inj h).2

/-- The executions of a program. -/
abbrev Ex (K : Job) (E : Type) := Exec (ids K.Th (Nat × Nat) (Nat × Nat) Loc K.S.host) E

/-- **A place that is no allocation's byte has one name.** -/
theorem lone_own (S : Launches) {Th : Type} {o : Option Nat} {l : Front.Loc} (h : ∀ i b, l ≠ .heap i b) : (ids Th (Nat × Nat) (Nat × Nat) Loc S.host).Lone (o, l) := by
  refine ⟨fun l' => ?_⟩
  have key : (ids Th (Nat × Nat) (Nat × Nat) Loc S.host).byte l' = (S.host.mapped.get rfl l').1 := rfl
  rw [key]
  obtain ⟨o', l'⟩ := l'
  cases l' with
  | heap i b =>
    have ne : ∀ {o''  i' b'}, ((o'', Front.Loc.heap i' b') : Loc) ≠ (o, l) := fun e => h _ _ (Prod.mk.inj e).2.symm
    have : ∃ o'' i' b', (S.host.mapped.get rfl (o', .heap i b)).1 = (o'', .heap i' b') := by
      show ∃ o'' i' b', (match o'.bind (S.launches[·]?) with | some g => ((none, .heap (g.memory i) b), (g.ℓ.allocs[i]?).elim ((g.multi[i - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base)) | none => ((o', .heap i b), 0) : Loc × Nat).1 = _
      split <;> exact ⟨_, _, _, rfl⟩
    obtain ⟨_, _, _, e⟩ := this
    rw [e]
    exact ⟨fun e => (ne e).elim, fun e => (ne e).elim⟩
  | _ => exact Iff.rfl

section
variable {S : Launches} {Th : Type} {o : Option Nat}
instance lone_meet {c w μ m : Nat} : (ids Th (Nat × Nat) (Nat × Nat) Loc S.host).Lone (o, .meet c w μ m) := lone_own S (by intro _ _ h; cases h)
instance lone_bar {c : Nat} {b : BarId} : (ids Th (Nat × Nat) (Nat × Nat) Loc S.host).Lone (o, .bar c b) := lone_own S (by intro _ _ h; cases h)
instance lone_round {c m : Nat} : (ids Th (Nat × Nat) (Nat × Nat) Loc S.host).Lone (o, .cround c m) := lone_own S (by intro _ _ h; cases h)
instance lone_wg {c w : Nat} : (ids Th (Nat × Nat) (Nat × Nat) Loc S.host).Lone (o, .wg c w) := lone_own S (by intro _ _ h; cases h)
instance lone_alloc {c n : Nat} : (ids Th (Nat × Nat) (Nat × Nat) Loc S.host).Lone (o, .alloc c n) := lone_own S (by intro _ _ h; cases h)
instance lone_byte {v c b} : (ids Th (Nat × Nat) (Nat × Nat) Loc S.host).Lone (o, .byte v c b) := lone_own S (by intro _ _ h; cases h)
instance lone_sm {K : Job} {c b : Nat} : (ids Th (Nat × Nat) (Nat × Nat) Loc S.host).Lone (sm K c b) := by unfold sm; infer_instance
end

theorem init_meet (K : Job) {c w μ m : Nat} : K.prog.init (K.own (.meet c w μ m)) = .arrived 0 := by
  show ((some K.κ.val).bind (K.S.launches[·]?)).elim _ _ = _
  rw [show (some K.κ.val).bind (K.S.launches[·]?) = some K.g from List.getElem?_eq_getElem K.κ.isLt]; rfl

/-- What a launch's thread names is marked with its launch. -/
theorem marked (k : Job) (t : Thread k) : Within (env k t) (fun l => l.1 = some k.κ.val) := by
  constructor
  · intro w al n l h; rw [env_locate] at h; obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · intro f hf al n l h; obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf h; rfl
  · intro b; rw [env_bar]
  · intro b; rw [env_round]
  · intro m n; rw [env_meet]
  · intro l h; rw [env_alloc] at h; obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · intro l h; rw [env_wg] at h; cases h; rfl
  · intro p h; rw [env_pair] at h; obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · intro p h l l' h'
    rw [env_pair] at h; obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
    dsimp only at h'
    split at h'
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h'; rfl
    · cases h'

namespace Crew
open Lachesis.Warp Paired

variable {K : Job} {C : Calls} {runs : K.Th → List (StepOut Loc)} {E : Type}

/-- An access at a meeting's word is the meeting's arrival, a wait there, or an arrival after it. -/
theorem meetAt {env : Env Reg Loc} {μ : Nat} {s : TState Reg} {r : StepOut Loc} (hF : Fp' NM env μ s r) {x : Loc} (hx : ¬NM x) {k j : Nat}
    {b : Access Loc Empty .thread} (hb : (r.own[k]?).bind (·[j]?) = some (.acc b)) (hl : x ∈ b.fp) :
    ∃ pre y ord told post, r.own = pre ++ syncEvs env s μ y ord told ++ post ∧ env.meet μ s.meets = x ∧ b.fp = [x] ∧
      (∀ k' j' l o ins, (r.own[k']?).bind (·[j']?) = some (.meet l o ins) → k' = pre.length ∧ j' = 0) ∧
      ((k = pre.length ∧ j = 1 ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        (pre.length + 1 < k ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        ∃ sm n v, b.op = .read sm (.wait (.reached n)) v) := by
  obtain ⟨-, pre, sync, post, he, hs, hpre, hpost⟩ := hF
  obtain ⟨st, hst, hj⟩ := bind_getElem_mem hb
  have hpl : ∀ {sy la : Bool}, Beside' NM env μ s sy la (.acc b) → la = true ∧ sy = true ∧ b.fp = [env.meet μ s.meets] ∧
      ((∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨ ∃ sm n v, b.op = .read sm (.wait (.reached n)) v) := by
    rintro sy la (h | h)
    · exact (hx (h x hl)).elim
    · exact h
  rw [he] at hst
  -- the record's stage `k`: before the rendezvous, in it, or after it
  by_cases hk1 : k < pre.length
  · rw [List.append_assoc, List.getElem?_append_left hk1] at hst
    exact absurd (hpl (hpre st (List.mem_of_getElem? hst) _ (List.mem_of_getElem? hj))).1 (by simp)
  rw [List.append_assoc, List.getElem?_append_right (by omega)] at hst
  rcases hs with rfl | ⟨y, ord, told, rfl⟩
  · simp only [List.nil_append] at hst
    exact absurd (hpl (hpost st (List.mem_of_getElem? hst) _ (List.mem_of_getElem? hj))).2.1 (by simp)
  have hmeet : ∀ k' j' l o ins, (r.own[k']?).bind (·[j']?) = some (.meet l o ins) → k' = pre.length ∧ j' = 0 := by
    intro k' j' l o ins h
    rw [he] at h
    obtain ⟨st', hst', hj'⟩ := bind_getElem_mem h
    by_cases hk' : k' < pre.length
    · rw [List.append_assoc, List.getElem?_append_left hk'] at hst'
      have := hpre st' (List.mem_of_getElem? hst') _ (List.mem_of_getElem? hj')
      simp [Beside', syncEvs] at this
    rw [List.append_assoc, List.getElem?_append_right (by omega)] at hst'
    obtain ⟨q, rfl⟩ : ∃ q, k' = pre.length + q := ⟨k' - pre.length, by omega⟩
    simp only [Nat.add_sub_cancel_left] at hst'
    rcases q with _ | _ | q
    · simp only [syncEvs, meetEv, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hst'
      subst hst'
      rcases j' with _ | _ | j' <;> simp at hj'
      exact ⟨rfl, rfl⟩
    · simp only [syncEvs, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hst'
      subst hst'; rcases j' with _ | j' <;> simp at hj'
    · simp only [syncEvs, List.cons_append, List.getElem?_cons_succ, List.nil_append] at hst'
      have := hpost st' (List.mem_of_getElem? hst') _ (List.mem_of_getElem? hj')
      simp [Beside', syncEvs] at this
  obtain ⟨q, rfl⟩ : ∃ q, k = pre.length + q := ⟨k - pre.length, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hst
  rcases q with _ | _ | q
  · simp only [syncEvs, meetEv, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hst
    subst hst
    rcases j with _ | _ | j <;> simp at hj
    subst hj
    simp only [List.mem_singleton] at hl; subst hl
    exact ⟨pre, y, ord, told, post, he, rfl, rfl, hmeet, .inl ⟨rfl, rfl, _, _, rfl⟩⟩
  · simp only [syncEvs, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hst
    subst hst
    rcases j with _ | j <;> simp at hj
    subst hj
    simp only [List.mem_singleton] at hl; subst hl
    exact ⟨pre, y, ord, told, post, he, rfl, rfl, hmeet, .inr (.inr ⟨_, _, _, rfl⟩)⟩
  · simp only [syncEvs, List.cons_append, List.getElem?_cons_succ, List.nil_append] at hst
    obtain ⟨-, -, hfp, hop⟩ := hpl (hpost st (List.mem_of_getElem? hst) _ (List.mem_of_getElem? hj))
    rw [hfp, List.mem_singleton] at hl
    refine ⟨pre, y, ord, told, post, he, hl.symm, hl ▸ hfp, hmeet, ?_⟩
    rcases hop with hop | hop
    · exact .inr (.inl ⟨by omega, hop⟩)
    · exact .inr (.inr hop)

section
variable {L : Type} [DecidableEq L]
/-- A record a thread issues (`Prog.Later`) has a valid step's events, besides a failure; or it is a failure alone. -/
theorem later_at {env : Env Reg L} {s : TState Reg} {rs : List (StepOut L)} {i : Nat} {r : StepOut L}
    (h : Prog.Later env s rs) (hi : rs[i]? = some r) :
    (∃ q s0 s1, Valid env s0 q s1 ∧ r.unit = q.unit ∧ ∀ {k j : Nat} {e : Ev L}, e ≠ .fail →
      ((r.own[k]?).bind (·[j]?) = some e ↔ (q.own[k]?).bind (·[j]?) = some e)) ∨ r = .fail ⟨[], []⟩ := by
  obtain ⟨z, h⟩ := h
  induction rs generalizing s i with
  | nil => simp at hi
  | cons r0 rs ih =>
    obtain ⟨s1, hv, h⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rcases hv with hv | hf
      · exact .inl ⟨_, _, _, hv, rfl, fun _ => .rfl⟩
      · obtain rfl | ⟨_, q, _, hv, rfl⟩ := hf.record
        exacts [.inr rfl, .inl ⟨q, _, _, hv, rfl, fun he => by simp [fail_at, he]⟩]
    | succ i => exact ih (by simpa using hi) h

/-- A run's meeting is the run's. -/
theorem meetIn_of_ownAt {Th : Type} {rs : Th → List (StepOut L)} {t : Th} {i k j : Nat} {l : L} {o : Offer}
    {ins : Offers} (h : ownAt rs t i k j = some (.meet l o ins)) : MeetIn (rs t) l o ins := by
  unfold ownAt at h
  generalize rs t = xs at h
  induction xs generalizing i with
  | nil => simp at h
  | cons r xs ih =>
    cases i with
    | zero => exact .inl ⟨k, j, by simpa using h⟩
    | succ i => exact .inr (ih (by simpa using h))

/-- **One issued record meets at a word**, where distinct counts have distinct words: a later record's meetings are
at a later count, past failed lines too (`next_meets`, `later_meets`). -/
theorem meet_record {env : Env Reg L} (hinj : ∀ μ μ' m m', env.meet μ m = env.meet μ' m' → m = m') :
    ∀ {rs : List (StepOut L)} {s : TState Reg}, Prog.Later env s rs → ∀ {i i' k k' j j' : Nat} {l : L}
      {o o' : Offer} {y y' : Offers}, ((rs[i]?).bind fun r => (r.own[k]?).bind (·[j]?)) = some (.meet l o y) →
      ((rs[i']?).bind fun r => (r.own[k']?).bind (·[j']?)) = some (.meet l o' y') → i = i'
  | [], _, _, i, _, _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | r0 :: rs, s, ⟨z, s1, hv, hr⟩, i, i', k, k', j, j', l, o, o', y, y', h, h' => by
    -- a meeting of the first record and a later one at one word: counts `s.meets` and at least `s.meets + 1`
    have hlate : ∀ {q kq jq k0 j0 : Nat} {oq o0 : Offer} {yq y0 : Offers},
        (r0.own[k0]?).bind (·[j0]?) = some (.meet l o0 y0) →
        ((rs[q]?).bind fun r => (r.own[kq]?).bind (·[jq]?)) = some (.meet l oq yq) → False := by
      intro q kq jq k0 j0 oq o0 yq y0 h0 hq
      obtain ⟨_, m, hm1, -, hlm⟩ := (later_meets hr).2 l oq yq (meetIn_of_ownAt (rs := fun _ : Unit => rs) (t := ()) hq)
      obtain ⟨hlt, hl0⟩ := next_meets hv
      rw [ite_eq_left ⟨l, o0, y0, k0, j0, h0⟩] at hlt
      obtain ⟨_, -, hl0⟩ := hl0 l o0 y0 ⟨k0, j0, h0⟩
      have := hinj _ _ _ _ (hl0.symm.trans hlm)
      omega
    cases i with
    | zero =>
      cases i' with
      | zero => rfl
      | succ i' => exact (hlate (by simpa using h) (by simpa using h')).elim
    | succ i =>
      cases i' with
      | zero => exact (hlate (by simpa using h') (by simpa using h)).elim
      | succ i' => exact congrArg (· + 1) (meet_record hinj ⟨z, hr⟩ (by simpa using h) (by simpa using h'))
end

/-- **An issued record's events are a `Valid` step's**, but for a failure (`later_at`). -/
theorem ownAt_step (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t))
    {th : K.Th} {i k j : Nat} {e : Ev Loc} (h : ownAt runs th i k j = some e)
    (he : e ≠ .fail) : ∃ r s0 s1, Valid (K.prog.env th) s0 r s1 ∧ ∀ {k j : Nat} {e : Ev Loc}, e ≠ .fail →
      (ownAt runs th i k j = some e ↔ (r.own[k]?).bind (·[j]?) = some e) := by
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, s0, s1, hv, -, hq⟩ | rfl := later_at (hL th) hr
  · exact ⟨q, s0, s1, hv, fun he => by rw [ownAt, hr, Option.bind_some, hq he]⟩
  · simp [fail_at, he] at h

/-- **Who touches a place of the launch's is its thread.** -/
theorem whose (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t)) {u : K.Th} {i k j : Nat} {x : Ev Loc} (h : ownAt runs u i k j = some x) {l : Front.Loc} (hl : K.own l ∈ x.fp) : ∃ t : Thread K, u = K.th t := by
  obtain ⟨κ, u⟩ := u
  obtain ⟨r, s0, s1, hv, hr⟩ := ownAt_step hL h (by rintro rfl; simp [Ev.fp] at hl)
  have hj := (hr (by rintro rfl; simp [Ev.fp] at hl)).1 h
  suffices e : some K.κ.val = some κ.val by
    obtain rfl : K.κ = κ := Fin.ext (Option.some.inj e)
    exact ⟨u, rfl⟩
  have hin := (MegaMoeEightGpus.foot (marked ⟨K.S, κ⟩ u) hv).2
  obtain ⟨st, hst, hj'⟩ := bind_getElem_mem hj
  cases x with
  | acc b => exact hin st (List.mem_of_getElem? hst) b (List.mem_of_getElem? hj') _ hl
  | meet l' o ins =>
    obtain rfl := List.mem_singleton.1 hl
    obtain ⟨μ, -, e⟩ := (next_meets (.inl hv)).2 _ _ _ ⟨k, j, hj⟩
    exact (congrArg Prod.fst e).trans ((marked ⟨K.S, κ⟩ u).meet _ _)
  | _ => simp [Ev.fp] at hl

/-- Nor does another launch's thread, by a unit of its. -/
theorem whose_unit (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t)) {u : K.Th} {n v j : Nat} {r : StepOut Loc} {b : Access Loc Nat .unit} (hr : (runs u)[n]? = some r) (hb : (r.unit[v]?).bind (·[j]?) = some b) {l : Front.Loc} (hl : K.own l ∈ b.fp) : ∃ t : Thread K, u = K.th t := by
  obtain ⟨κ, u⟩ := u
  obtain ⟨q, s0, s1, hv, hq, -⟩ | rfl := later_at (hL _) hr
  swap; · simp [StepOut.fail] at hb
  rw [hq] at hb
  obtain ⟨us, hus, hb⟩ := bind_getElem_mem hb
  have := (MegaMoeEightGpus.foot (marked ⟨K.S, κ⟩ u) hv).1 us (List.mem_of_getElem? hus) b (List.mem_of_getElem? hb) _ hl
  obtain rfl : K.κ = κ := Fin.ext (Option.some.inj this)
  exact ⟨u, rfl⟩

/-- **A launch's access at a meeting word** lies in its step's rendezvous (`Fp.meetAt`; no placed location is a
meeting word, `placed_nm`): the thread's warp's word of its count, the record's one meeting at its stage. -/
theorem meet_word {t : Thread K} {s0 s1 : TState Reg} {r : StepOut Loc}
    (hv : Valid (env K t) s0 r s1) {c w μ m k j : Nat} {b : Access Loc Empty .thread}
    (hb : (r.own[k]?).bind (·[j]?) = some (.acc b)) (hl : K.own (.meet c w μ m) ∈ b.fp) :
    ∃ pre y ord told post, r.own = pre ++ syncEvs (env K t) s0 μ y ord told ++ post ∧
      ((t.1 : Nat) = c ∧ (t.2 : Nat) / 32 = w ∧ s0.meets = m) ∧ b.fp = [K.own (.meet c w μ m)] ∧
      (∀ k' j' l o ins, (r.own[k']?).bind (·[j']?) = some (.meet l o ins) → k' = pre.length ∧ j' = 0) ∧
      ((k = pre.length ∧ j = 1 ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        (pre.length + 1 < k ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        ∃ sm n v, b.op = .read sm (.wait (.reached n)) v) := by
  obtain ⟨μ', hF⟩ := foot_env K t hv
  obtain ⟨pre, y, ord, told, post, he, hx, hfp, hpos, hc⟩ := meetAt hF (fun h => h _ c w μ m rfl) hb hl
  rw [env_meet] at hx
  obtain ⟨h1, h2, rfl, h3⟩ := Front.Loc.meet.inj (Prod.mk.inj hx).2
  exact ⟨pre, y, ord, told, post, he, ⟨h1, h2, h3⟩, hfp, hpos, hc⟩

/-- **Every event at a meeting word is a lane's meeting, arrival or wait there**, besides its initial value
(`meet_word`; no unit's access is at one, `step_fp`). -/
theorem meet_events (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t)) {G : Ex K E} (hx : K.prog.ExecutesUpTo runs G) (c w μ m : Nat)
    (e : E) (hel : G.In e (K.own (.meet c w μ m))) (hi : ¬G.IsInit e) :
    G.Arrival (K.own (.meet c w μ m)) e ∨ (∃ t r k o i, G.ev e = .own t r k (.meet (K.own (.meet c w μ m)) o i)) ∨
      ∃ t r k s n v, G.ev e = .own t r k (.acc ⟨[K.own (.meet c w μ m)], .read s (.wait (.reached n)) v⟩) := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  cases hev : G.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own th rr k x =>
    obtain ⟨n, j, rfl, -, hj⟩ := Prog.own_name hn hev
    have hel' : K.own (.meet c w μ m) ∈ x.fp := (lone_meet.mem).1 (by simpa only [Exec.In, Exec.fp_own hev] using hel)
    obtain ⟨t, rfl⟩ := whose hL hj hel'
    have hx : x ≠ .fail := by rintro rfl; simp [Ev.fp] at hel'
    obtain ⟨r, s0, s1, hv, hr⟩ := ownAt_step hL hj hx
    have hj' := (hr hx).1 hj
    clear hj hr hx
    cases x
    all_goals try (simp [Ev.fp] at hel'; done)
    case acc b =>
      obtain ⟨fp, op⟩ := b
      obtain ⟨_, _, _, _, _, -, -, hfp, -, hc⟩ := meet_word hv hj' hel'
      simp only at hfp hc
      subst hfp
      rcases hc with ⟨-, -, sm, u, rfl⟩ | ⟨-, sm, u, rfl⟩ | ⟨sm, n', v, rfl⟩
      · exact .inl ⟨t, _, k, sm, u, hev⟩
      · exact .inl ⟨t, _, k, sm, u, hev⟩
      · exact .inr (.inr ⟨t, _, k, sm, n', v, rfl⟩)
    case meet =>
      simp only [Ev.fp, List.mem_singleton] at hel'
      subst hel'
      exact .inr (.inl ⟨t, _, k, _, _, rfl⟩)
  | unit i b =>
    obtain ⟨th, n, u, j, r, b0, -, hrn, hb0, -, heq⟩ := Prog.unit_name hn hev
    have hel' : K.own (.meet c w μ m) ∈ b0.fp := by
      rw [← congrArg Access.fp heq]; exact (lone_meet.mem).1 (by simpa only [Exec.In, Exec.fp_unit hev] using hel)
    obtain ⟨q, s0, s1, hv, hq, -⟩ | rfl := later_at (hL th) hrn
    swap; · simp [StepOut.fail] at hb0
    rw [hq] at hb0
    obtain ⟨-, hu, -⟩ := foot_env ⟨K.S, th.1⟩ th.2 hv
    obtain ⟨us, hus, hb⟩ := bind_getElem_mem hb0
    exact (hu us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hb) _ hel' _ c w μ m rfl).elim

/-- **A meeting word is counted** (`Exec.Counted`): its initial value counts no arrival (`Loc.init`'s `.meet` arm), and
every other event at it is a lane's meeting, arrival or wait there (`meet_events`). -/
theorem meet_counted (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t)) {G : Ex K E} (hx : K.prog.ExecutesUpTo runs G) (c w μ m : Nat) :
    G.Counted (K.own (.meet c w μ m)) := by
  refine ⟨?_, meet_events hL hx c w μ m⟩
  rintro w' ⟨l', v, hw⟩ hwl
  simp only [Exec.In, Exec.fp, hw, List.mem_singleton] at hwl
  subst hwl
  simp only [Exec.wv, hw, hx.initial_value hw]; exact init_meet K

/-- **An arrival at a meeting word is its warp's, beside its meeting** (`meet_word`: `syncEvs`' first stage holds the
record's meeting). -/
theorem arrive_meets (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t)) {G : Ex K E} (hx : K.prog.ExecutesUpTo runs G) {c w μ m : Nat}
    {th : Thread K} {a : E} {r k s u}
    (ha : G.ev a = .own th r k (.acc ⟨[K.own (.meet c w μ m)], .rmw s .rendezvousArrive none u⟩)) :
    (th.1 : Nat) = c ∧ (th.2 : Nat) / 32 = w ∧ ∃ i k j o y, ownAt runs th i k j = some (.meet (K.own (.meet c w μ m)) o y) := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  obtain ⟨n, j, rfl, -, hj⟩ := Prog.own_name hn ha
  obtain ⟨r, s0, s1, hv, hr⟩ := ownAt_step hL hj (by simp)
  obtain ⟨pre, y, ord, told, post, he, ⟨h1, h2, h3⟩, -⟩ := meet_word hv ((hr (by simp)).1 hj) (List.mem_singleton_self _)
  refine ⟨h1, h2, n, pre.length, 0, ⟨s0.pc, y⟩, told.ins, (hr (by simp)).2 ?_⟩
  simp [he, syncEvs, meetEv, env_meet, h1, h2, h3]

/-- **An arrival at a meeting word shares its stage with its record's meeting there, or follows its record's rendezvous
wait there** (`meet_word`): `syncEvs`' first stage, or a `tcgen05.alloc` leader's second arrival, after `syncEvs`'
wait. -/
theorem arrive_stage (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t))
    {th : Thread K} {i k j c w μ m : Nat} {s u}
    (ha : ownAt runs th i k j = some (.acc ⟨[K.own (.meet c w μ m)], .rmw s .rendezvousArrive none u⟩)) :
    (∃ j' o y, ownAt runs th i k j' = some (.meet (K.own (.meet c w μ m)) o y)) ∨
      ∃ k' < k, ∃ j' sem v, ownAt runs th i k' j' =
        some (.acc ⟨[K.own (.meet c w μ m)], .read sem (.wait (.reached ((env K th).peers μ))) v⟩) := by
  obtain ⟨r, s0, s1, hv, hr⟩ := ownAt_step hL ha (by simp)
  obtain ⟨pre, y, ord, told, post, he, ⟨h1, h2, h3⟩, -, -, hc⟩ := meet_word hv ((hr (by simp)).1 ha) (List.mem_singleton_self _)
  rcases hc with ⟨rfl, -, -⟩ | ⟨hk, -⟩ | ⟨_, _, _, hop⟩
  · exact .inl ⟨0, ⟨s0.pc, y⟩, told.ins, (hr (by simp)).2 (by simp [he, syncEvs, meetEv, env_meet, h1, h2, h3])⟩
  · refine .inr ⟨pre.length + 1, hk, 0, if ord then .strong .acquire .cta else .weak, (told.own 1), (hr (by simp)).2 ?_⟩
    simp [he, syncEvs, env_meet, h1, h2, h3]
  · cases hop

/-- **An arrival at a meeting word sharing its stage with a meeting there** is the stage's second event, and every
meeting of the record lies in that stage (`meet_word`). -/
theorem arrive_beside {t : Thread K} {s0 s1 : TState Reg} {r : StepOut Loc}
    (hv : Valid (env K t) s0 r s1) {k j j1 c w μ m : Nat} {sm u} {o : Offer} {y : Offers}
    (ha : (r.own[k]?).bind (·[j]?) = some (.acc ⟨[K.own (.meet c w μ m)], .rmw sm .rendezvousArrive none u⟩))
    (hm : (r.own[k]?).bind (·[j1]?) = some (.meet (K.own (.meet c w μ m)) o y)) :
    j = 1 ∧ ∀ (k' j' : Nat) (l : Loc) (o : Offer) (ins : Offers),
      (r.own[k']?).bind (·[j']?) = some (.meet l o ins) → k' = k := by
  obtain ⟨pre, _, _, _, _, -, -, -, hpos, hc⟩ := meet_word hv ha (List.mem_singleton_self _)
  have hk := (hpos _ _ _ _ _ hm).1
  refine ⟨?_, fun k' j' l o ins h => (hpos _ _ _ _ _ h).1.trans hk.symm⟩
  rcases hc with ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨_, _, _, hop⟩
  · rfl
  · omega
  · cases hop

/-- **A lane arrives once beside its meeting at a word**: two arrivals of one thread at one meeting word, each in a stage
holding its record's meeting there, are one (one record meets at the word, `meet_record`; one stage of it, with one
arrival, `arrive_beside`). -/
theorem arrive_once (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t))
    {th : Thread K} {i k j j1 i' k' j' j1' c w μ m : Nat}
    {s u s' u'} {o o' : Offer} {y y' : Offers}
    (ha : ownAt runs th i k j = some (.acc ⟨[K.own (.meet c w μ m)], .rmw s .rendezvousArrive none u⟩))
    (hm : ownAt runs th i k j1 = some (.meet (K.own (.meet c w μ m)) o y))
    (ha' : ownAt runs th i' k' j' = some (.acc ⟨[K.own (.meet c w μ m)], .rmw s' .rendezvousArrive none u'⟩))
    (hm' : ownAt runs th i' k' j1' = some (.meet (K.own (.meet c w μ m)) o' y')) : i = i' ∧ k = k' ∧ j = j' := by
  obtain rfl : i = i' := meet_record (env := env K th) (fun _ _ _ _ h => by rw [env_meet, env_meet] at h; exact (Front.Loc.meet.inj (Prod.mk.inj h).2).2.2.2) (hL th) hm hm'
  obtain ⟨r, s0, s1, hv, hr⟩ := ownAt_step hL ha (by simp)
  have hm1' := (hr (by simp)).1 hm'
  obtain ⟨rfl, hall⟩ := arrive_beside hv ((hr (by simp)).1 ha) ((hr (by simp)).1 hm)
  obtain ⟨rfl, -⟩ := arrive_beside hv ((hr (by simp)).1 ha') hm1'
  exact ⟨rfl, (hall _ _ _ _ _ hm1').symm, rfl⟩

/-- Blocking rendezvous reads prior to an arrival in the same record belong to the execution. -/
def Covered (runs : K.Th → List (StepOut Loc))
    (G : Ex K E) : Prop :=
  ∀ {a t i k l s u k' j' sem n v}, G.ev a = .own t (t, i) k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩) →
    k' < k → ownAt runs t i k' j' = some (.acc ⟨[l], .read sem (.wait (.reached n)) v⟩) →
    ∃ e, G.ev e = .own t (t, i) k' (.acc ⟨[l], .read sem (.wait (.reached n)) v⟩)

/-- An arrival in the same stage as its lane's meeting. -/
def Joined (runs : K.Th → List (StepOut Loc))
    (G : Ex K E) (l : Loc)
    (t : Thread K) (a : E) : Prop :=
  ∃ i k s u, G.ev a = .own t (t, i) k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩) ∧
    ∃ j o y, ownAt runs t i k j = some (.meet l o y)

open Classical in
/-- **A rendezvous wait's count is its lanes'**: where the arrivals at a meeting word (`A`) coherence-before an arrival
`w'`, with it, number at least `n`, at most the word's participants (`hpe`, `Env.peers`), at least `n` threads arrive there. A lane arrives once at its meeting
(`syncEvs`); a `tcgen05.alloc`'s leading lane arrives again at the same word (`Instr.step`'s `alloc` arm, `tcStep`), but
only after its own rendezvous wait has counted the participants' first arrivals. -/
theorem wait_lanes (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t))
    (hx : K.prog.ExecutesUpTo runs G) (hcov : Covered runs G)
    (hadm : G.Admitted) {c w μ m : Nat} {A : Finset E} (hA : ∀ a, a ∈ A ↔ G.Arrival (K.own (.meet c w μ m)) a) {w' : E}
    (hwA : w' ∈ A) {n : Nat} (hn : n ≤ (A.filter (G.co · w')).card + 1)
    (hpe : ∀ t : Thread K, (t.1 : Nat) = c → (t.2 : Nat) / 32 = w → n ≤ (env K t).peers μ) :
    n ≤ (Finset.univ.filter fun th : Thread K => ∃ a,
      Joined runs G (K.own (.meet c w μ m)) th a ∧ (a = w' ∨ G.co a w')).card := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Nat.zero_le _
  have hC := meet_counted hL hx c w μ m
  obtain ⟨name, hinj, -, hn', hro, -⟩ := id hx
  have hinA : ∀ b ∈ A, G.In b (K.own (.meet c w μ m)) := fun b hb => by
    obtain ⟨t, r, k, s, u, he⟩ := (hA b).1 hb
    simp only [Exec.In, Exec.fp_own he]; exact lone_meet.mem.2 (by simp [Ev.fp])
  have hnot : ∀ a, a ∉ A.filter (G.co · a) := fun a h => hadm.wf.co_irrefl a (Finset.mem_filter.1 h).2
  -- An early arrival: beside its record's meeting at the word (`arrive_stage`'s first case).
  let Early : E → Prop := fun a => ∃ th, Joined runs G (K.own (.meet c w μ m)) th a
  let S := insert w' (A.filter (G.co · w'))
  have hsub : S ⊆ A := Finset.insert_subset hwA (Finset.filter_subset _ _)
  have hcoS : ∀ a ∈ S, a = w' ∨ G.co a w' := by
    intro a ha
    rcases Finset.mem_insert.1 ha with he | hm
    · exact .inl he
    · exact .inr (Finset.mem_filter.1 hm).2
  have hdown : ∀ a ∈ A, ∀ b ∈ S, G.co a b → a ∈ S := by
    intro a ha b hb hab
    refine Finset.mem_insert.2 (.inr (Finset.mem_filter.2 ⟨ha, ?_⟩))
    rcases hcoS b hb with rfl | hbw
    · exact hab
    · exact hadm.wf.co_trans a b _ hab hbw ⟨_, hinA a ha, hinA _ hwA⟩
  -- Early arrivals of distinct events are of distinct threads (`arrive_once`; events are named by position).
  suffices h : ∃ B : Finset E, B ⊆ S ∧ (∀ a ∈ B, Early a) ∧ n ≤ B.card by
    obtain ⟨B, hB, hS, hnS⟩ := h
    refine hnS.trans ((Finset.card_le_card_of_injOn G.thOf
      (t := (Finset.univ.filter fun th : Thread K => ∃ a,
        Joined runs G (K.own (.meet c w μ m)) th a ∧ (a = w' ∨ G.co a w')).map
        ⟨fun u => some (K.th u), fun _ _ h => K.th_inj (Option.some.inj h)⟩) ?_ ?_).trans (Finset.card_map _).le)
    · intro a ha
      obtain ⟨th, i, k, s, u, he, hm⟩ := hS a ha
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨th, ⟨a, ⟨_, _, _, _, he, hm⟩, hcoS a (hB ha)⟩, congrArg some rfl |>.trans (by simp only [Exec.thOf, he])⟩
    · intro a ha a' ha' heq
      obtain ⟨th, i, k, s, u, he, j1, o, y, hm⟩ := hS a ha
      obtain ⟨th', i', k', s', u', he', j1', o', y', hm'⟩ := hS a' ha'
      obtain rfl : th = th' := K.th_inj (by simpa [Exec.thOf, he, he'] using heq)
      obtain ⟨i0, j, h0, hna, hown⟩ := Prog.own_name hn' he
      obtain ⟨i0', j', h0', hna', hown'⟩ := Prog.own_name hn' he'
      simp only [Prod.mk.injEq, true_and] at h0 h0'
      subst h0 h0'
      obtain ⟨rfl, rfl, rfl⟩ := arrive_once hL hown hm hown' hm'
      exact hinj (hna.trans hna'.symm)
  -- Every arrival early: those up to `w'` are of as many threads.
  by_cases hall : ∀ a ∈ S, Early a
  · exact ⟨S, Finset.Subset.refl _, hall, by unfold S; rwa [Finset.card_insert_of_notMem (hnot w')]⟩
  -- Else a coherence-first late arrival `a2`, after its record's rendezvous wait (`arrive_stage`), which counted the
  -- participants' arrivals, all coherence-before `a2`, so early.
  push Not at hall
  obtain ⟨a2, ha2, hmin⟩ := Finset.exists_min_image (S.filter (¬Early ·)) (fun a => (A.filter (G.co · a)).card)
    (let ⟨a, ha, hne⟩ := hall; ⟨a, Finset.mem_filter.2 ⟨ha, hne⟩⟩)
  obtain ⟨ha2S, ha2e⟩ := Finset.mem_filter.1 ha2
  have ha2A := hsub ha2S
  have hearly : ∀ b ∈ A, G.co b a2 → Early b := fun b hb hba => by
    by_contra hne
    refine absurd (hmin b (Finset.mem_filter.2 ⟨hdown b hb a2 ha2S hba, hne⟩)) (not_le.2 (Finset.card_lt_card ?_))
    refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨b, Finset.mem_filter.2 ⟨hb, hba⟩, hnot b⟩
    obtain ⟨hxA, hxb⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hxA, hadm.wf.co_trans x b a2 hxb hba ⟨_, hinA x hxA, hinA a2 ha2A⟩⟩
  obtain ⟨th, r, k, s, u, he2⟩ := (hA a2).1 ha2A
  obtain ⟨i, j, rfl, -, hown⟩ := Prog.own_name hn' he2
  obtain ⟨th, rfl⟩ := whose hL hown (l := .meet c w μ m) (by simp [Ev.fp])
  obtain ⟨k', hk', j', sem, v, hwait⟩ := (arrive_stage hL hown).resolve_left fun h => ha2e ⟨th, i, k, s, u, he2, h⟩
  have hpe := hpe th (arrive_meets hL hx he2).1 (arrive_meets hL hx he2).2.1
  obtain ⟨ew, hew⟩ := hcov he2 hk' hwait
  obtain ⟨w0, hw0A, hrf, hans⟩ := hC.source hadm hA (hpos.trans_le hpe) hew
  obtain ⟨hww, -, hlw, -⟩ := hadm.wf.rf_wf w0 _ ew hrf
  -- The wait precedes `a2` in time (`Enables`), so it reads no write coherence-after `a2` (`arrive_before`,
  -- `Admitted.time`).
  have hwa2 : G.Writes a2 := by simp [Exec.Writes, Exec.acc?, he2, Op.writes]
  have hen : G.Before ew a2 := Relation.TransGen.single (.inl (.inl ⟨.inl (by
    simp [Exec.blocks, Exec.acc?, hew, Op.blocks]), Prog.po_own hro hew he2 (.inr ⟨rfl, hk'⟩),
    .inr ⟨.inl hwa2, .inr (.inl fun h => h.2 (by simp [Exec.Reads, Exec.acc?, he2, Op.reads]))⟩⟩))
  have hco : G.co w0 a2 := by
    refine (hadm.wf.co_total w0 a2 hww hwa2 ⟨_, hlw, hinA a2 ha2A⟩ ?_).resolve_right fun h => ?_
    · rintro rfl; exact hadm.time.2 _ _ _ hrf hen
    · exact hadm.time.2 _ _ _ hrf (Relation.TransGen.trans hen (arrive_before hadm hC hA a2 ha2A w0 hw0A h))
  have hw0S := hdown _ hw0A _ ha2S hco
  refine ⟨insert w0 (A.filter (G.co · w0)), Finset.insert_subset hw0S (fun b hb =>
    hdown _ (Finset.mem_filter.1 hb).1 _ hw0S (Finset.mem_filter.1 hb).2),
    fun b hb => ?_, by rw [Finset.card_insert_of_notMem (hnot w0)]; omega⟩
  rcases Finset.mem_insert.1 hb with rfl | hb'
  · exact hearly _ hw0A hco
  · obtain ⟨hbA, hbw⟩ := Finset.mem_filter.1 hb'
    exact hearly b hbA (hadm.wf.co_trans b w0 a2 hbw hco ⟨_, hinA b hbA, hinA a2 ha2A⟩)

/-- Every lane of the warp has an arrival at or before the wait's source, beside its meeting. -/
theorem lane_joined (hpd : Setup K C) (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t))
    {G : Ex K E} (hx : K.prog.ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {c w m : Nat} {b : E} {t r k sem v}
    (hb : G.ev b = .own t r k (.acc ⟨[K.own (.meet c w full m)], .read sem (.wait (.reached 32)) v⟩))
    (q : Fin 32) :
    ∃ z, G.Arrival (K.own (.meet c w full m)) z ∧ G.rf z (K.own (.meet c w full m)) b ∧
      ∃ u : Thread K, (env K u).lane = q ∧ ∃ a, Joined runs G (K.own (.meet c w full m)) u a ∧ (a = z ∨ G.co a z) := by
  classical
  have hC := meet_counted hL hx c w full m
  let A := (Exec.Counted.finite hx (K.own (.meet c w full m))).toFinset
  have hA : ∀ a, a ∈ A ↔ G.Arrival (K.own (.meet c w full m)) a := by simp [A]
  obtain ⟨z, hz, hrf, hans⟩ := hC.source ha hA (by decide) hb
  let P := fun u : Thread K => ∃ a, Joined runs G (K.own (.meet c w full m)) u a ∧ (a = z ∨ G.co a z)
  have h32 : 32 ≤ (Finset.univ.filter P).card := by
    convert wait_lanes hL hx hcov ha hA hz hans fun u _ _ => (hpd.peers u).ge
  let Q := fun q => ∃ u : Thread K, (env K u).lane = q ∧ P u
  have hq : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
    refine Finset.card_le_card_of_injOn (fun u => (env K u).lane) ?_ ?_
    · intro u hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u, rfl, (Finset.mem_filter.1 hu).2⟩
    · intro u hu u' hu' heq
      obtain ⟨_, ⟨_, _, _, _, he, -⟩, -⟩ := (Finset.mem_filter.1 hu).2
      obtain ⟨_, ⟨_, _, _, _, he', -⟩, -⟩ := (Finset.mem_filter.1 hu').2
      obtain ⟨h1, h2, -⟩ := arrive_meets hL hx he
      obtain ⟨h1', h2', -⟩ := arrive_meets hL hx he'
      have hl : (u.2 : Nat) % 32 = (u'.2 : Nat) % 32 := by rw [← Setup.lane, ← Setup.lane]; exact congrArg Fin.val heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact ⟨z, (hA z).1 hz, hrf, all_arrived (P := Q) (n := 32) (by simp) (by convert h32.trans hq) q⟩

theorem joined (hpd : Setup K C) (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t))
    {G : Ex K E} (hx : K.prog.ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {c w m : Nat} {b : E} {t r k sem v}
    (hb : G.ev b = .own t r k (.acc ⟨[K.own (.meet c w full m)], .read sem (.wait (.reached 32)) v⟩))
    {u : Thread K} (hc : (u.1 : Nat) = c) (hw' : u.2.val / 32 = w) :
    ∃ z, G.Arrival (K.own (.meet c w full m)) z ∧ G.rf z (K.own (.meet c w full m)) b ∧
      ∃ a, Joined runs G (K.own (.meet c w full m)) u a ∧ (a = z ∨ G.co a z) := by
  obtain ⟨z, hz, hrf, u', hu', a, hJ, hco⟩ := lane_joined hpd hL hx hcov ha hb (env K u).lane
  obtain ⟨_, _, _, _, he, _⟩ := id hJ
  obtain ⟨h1, h2, -⟩ := arrive_meets hL hx he
  have hl : (u'.2 : Nat) % 32 = (u.2 : Nat) % 32 := by rw [← Setup.lane, ← Setup.lane]; exact congrArg Fin.val hu'
  obtain rfl : u' = u := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact ⟨z, hz, hrf, a, hJ, hco⟩

/-- A returned rendezvous wait has every supplier, even in the admitted restriction of a stall. -/
theorem instance_full (hpd : Setup K C) (hL : ∀ t, Prog.Later (K.prog.env t) (K.prog.env t).start (runs t)) (hm : K.prog.Met runs)
    {G : Ex K E} (hx : K.prog.ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {t : Thread K} {i k j c w m : Nat} {o : Offer} {ins : Offers} {b : E} {r k' sem v}
    (h : ownAt runs t i k j = some (.meet (K.own (.meet c w full m)) o ins))
    (hb : G.ev b = .own t r k' (.acc ⟨[K.own (.meet c w full m)], .read sem (.wait (.reached 32)) v⟩)) :
    ∀ q, (ins q).isSome := by
  intro q
  obtain ⟨_, _, _, u, hl, _, ⟨i', k'', _, _, _, j', o', ins', h'⟩, _⟩ := lane_joined hpd hL hx hcov ha hb q
  exact Option.isSome_iff_exists.2 ⟨o', (hm t i k j _ o ins h q o').2 ⟨u, i', k'', j', ins', h', hl⟩⟩

end Crew
end Lachesis.MegaMoeEightGpus
