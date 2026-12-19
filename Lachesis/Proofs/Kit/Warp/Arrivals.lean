import Proofs.Kit.Warp.Sites
import Proofs.Kit.Warp.Later

/-!
# The contributors to a returned rendezvous wait

An arrival in the same stage as the meeting belongs to a unique lane. There can be
an extra arrival (the leader of `tcgen05.alloc`), but it follows a returned wait
at the word. Coherence through the arrival chain and time put all of that wait's
sources before the extra arrival. This also works in a stall’s admitted restriction:
a later arrival cannot be done without that blocking read (`Exec.Enables`).
-/

namespace Lachesis.Warp

open Lachesis.Front

variable {d : KDecoded} {ℓ : KLaunch} {C : Cert}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}

/-- **An issued record's event is a `Valid` step's**: the record it lies in is the thread's step from some state, since
passing a failed line emits nothing (`Prog.Later`, `later_at`). -/
theorem ownAt_step (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    {th : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j : Nat} {e : Ev Loc} (h : ownAt runs th i k j = some e) :
    ∃ r s0 s1, (runs th)[i]? = some r ∧ Valid ((ℓ.prog d).env th) s0 r s1 ∧ (r.own[k]?).bind (·[j]?) = some e := by
  unfold ownAt at h
  cases hrn : (runs th)[i]? with
  | none => simp [hrn] at h
  | some r =>
    rw [hrn, Option.bind_some] at h
    rcases later_at (hL th) hrn with ⟨s0, s1, hv⟩ | rfl
    · exact ⟨r, s0, s1, rfl, hv, h⟩
    · simp at h

/-- **A launch's access at a meeting word** lies in its step's rendezvous (`Fp.meetAt`; no placed location is a
meeting word, `placed_nm`): the thread's warp's word of its count, the record's one meeting at its stage. -/
theorem meet_word (hpd : d.paired = false) {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s0 s1 : TState Reg} {r : StepOut Loc}
    (hv : Valid ((ℓ.prog d).env t) s0 r s1) {c w m k j : Nat} {b : Access Loc Empty .thread}
    (hb : (r.own[k]?).bind (·[j]?) = some (.acc b)) (hl : Loc.meet c w m ∈ b.fp) :
    ∃ pre y ord mt post, r.own = pre ++ syncEvs ((ℓ.prog d).env t) s0 y ord mt ++ post ∧
      ((t.1 : Nat) = c ∧ (t.2 : Nat) / 32 = w ∧ s0.meets = m) ∧ b.fp = [.meet c w m] ∧
      (∀ k' j' l o ins, (r.own[k']?).bind (·[j']?) = some (.meet l o ins) → k' = pre.length ∧ j' = 0) ∧
      ((k = pre.length ∧ j = 1 ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        (pre.length + 1 < k ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        ∃ sm n v, b.op = .read sm (.wait (.reached n)) v) := by
  obtain ⟨g, i, -, hF⟩ := step_fp (env_pair hpd t) hv
  obtain ⟨pre, y, ord, mt, post, he, hx, hfp, hpos, hc⟩ := hF.meetAt (fun wr h => placed_nm h c w m rfl) hb hl
  rw [env_meet] at hx
  simp only [Loc.meet.injEq] at hx
  exact ⟨pre, y, ord, mt, post, he, hx, hfp, hpos, hc⟩

/-- **Every event at a meeting word is a lane's meeting, arrival or wait there**, besides its initial value
(`meet_word`; no unit's access is at one, `step_fp`). -/
theorem meet_events (hpd : d.paired = false)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) {E : Type}
    {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} (hx : (ℓ.prog d).ExecutesUpTo runs G) (c w m : Nat)
    (e : E) (hel : G.In e (.meet c w m)) (hi : ¬G.IsInit e) :
    G.Arrival (.meet c w m) e ∨ (∃ t r k o i, G.ev e = .own t r k (.meet (.meet c w m) o i)) ∨
      ∃ t r k s n v, G.ev e = .own t r k (.acc ⟨[.meet c w m], .read s (.wait (.reached n)) v⟩) := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  cases hev : G.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own th rr k x =>
    obtain ⟨n, j, rfl, -, hj⟩ := Prog.own_name hn hev
    have hel' : Loc.meet c w m ∈ x.fp := by simpa [Exec.In, Exec.fp, hev] using hel
    obtain ⟨r, s0, s1, -, hv, hj'⟩ := ownAt_step hL hj
    clear hj
    cases x
    all_goals try (simp [Ev.fp] at hel'; done)
    case acc b =>
      obtain ⟨fp, op⟩ := b
      obtain ⟨_, _, _, _, _, -, -, hfp, -, hc⟩ := meet_word hpd hv hj' hel'
      simp only at hfp hc
      subst hfp
      rcases hc with ⟨-, -, sm, u, rfl⟩ | ⟨-, sm, u, rfl⟩ | ⟨sm, n', v, rfl⟩
      · exact .inl ⟨th, _, k, sm, u, hev⟩
      · exact .inl ⟨th, _, k, sm, u, hev⟩
      · exact .inr (.inr ⟨th, _, k, sm, n', v, rfl⟩)
    case meet =>
      simp only [Ev.fp, List.mem_singleton] at hel'
      subst hel'
      exact .inr (.inl ⟨th, _, k, _, _, rfl⟩)
  | unit i b =>
    obtain ⟨th, n, u, j, r, b0, -, hrn, hb0, -, heq⟩ := Prog.unit_name hn hev
    have hel' : Loc.meet c w m ∈ b0.fp := by
      rw [← congrArg Access.fp heq]; simpa [Exec.In, Exec.fp, hev] using hel
    obtain ⟨s0, s1, hv⟩ | rfl := later_at (hL th) hrn
    swap; · simp at hb0
    obtain ⟨g, ins, -, hu, -⟩ := step_fp (env_pair hpd th) hv
    obtain ⟨us, hus, hb⟩ := bind_getElem_mem hb0
    exact (placed_nm (hu us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hb) _ hel') c w m rfl).elim

/-- **A meeting word is counted** (`Exec.Counted`): its initial value counts no arrival (`Loc.init`'s `.meet` arm), and
every other event at it is a lane's meeting, arrival or wait there (`meet_events`). -/
theorem meet_counted (hpd : d.paired = false)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) {E : Type}
    {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} (hx : (ℓ.prog d).ExecutesUpTo runs G) (c w m : Nat) :
    G.Counted (.meet c w m) := by
  refine ⟨?_, meet_events hpd hL hx c w m⟩
  rintro w' ⟨l', v, hw⟩ hwl
  simp only [Exec.In, Exec.fp, hw, List.mem_singleton] at hwl
  subst hwl
  simp [Exec.wv, hw, hx.initial_value hw, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]

/-- **An arrival at a meeting word is its warp's, beside its meeting** (`meet_word`: `syncEvs`' first stage holds the
record's meeting). -/
theorem arrive_meets (hpd : d.paired = false)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) {E : Type}
    {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} (hx : (ℓ.prog d).ExecutesUpTo runs G) {c w m : Nat}
    {th : Fin ℓ.nctas × Fin ℓ.nthreads} {a : E} {r k s u}
    (ha : G.ev a = .own th r k (.acc ⟨[.meet c w m], .rmw s .rendezvousArrive none u⟩)) :
    (th.1 : Nat) = c ∧ (th.2 : Nat) / 32 = w ∧ ∃ i k j o y, ownAt runs th i k j = some (.meet (.meet c w m) o y) := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  obtain ⟨n, j, rfl, -, hj⟩ := Prog.own_name hn ha
  obtain ⟨r, s0, s1, hrn, hv, hj⟩ := ownAt_step hL hj
  obtain ⟨pre, y, ord, mt, post, he, ⟨h1, h2, h3⟩, -⟩ := meet_word hpd hv hj (List.mem_singleton_self _)
  refine ⟨h1, h2, n, pre.length, 0, ⟨s0.pc, y⟩, mt.1, ?_⟩
  simp [ownAt, hrn, he, syncEvs, meetEv, env_meet, h1, h2, h3]

/-- **An arrival at a meeting word shares its stage with its record's meeting there, or follows its record's rendezvous
wait there** (`meet_word`): `syncEvs`' first stage, or a `tcgen05.alloc` leader's second arrival, after `syncEvs`'
wait. -/
theorem arrive_stage (hpd : d.paired = false)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    {th : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j c w m : Nat} {s u}
    (ha : ownAt runs th i k j = some (.acc ⟨[.meet c w m], .rmw s .rendezvousArrive none u⟩)) :
    (∃ j' o y, ownAt runs th i k j' = some (.meet (.meet c w m) o y)) ∨
      ∃ k' < k, ∃ j' sem v, ownAt runs th i k' j' =
        some (.acc ⟨[.meet c w m], .read sem (.wait (.reached ((ℓ.prog d).env th).peers)) v⟩) := by
  obtain ⟨r, s0, s1, hrn, hv, hj⟩ := ownAt_step hL ha
  obtain ⟨pre, y, ord, mt, post, he, ⟨h1, h2, h3⟩, -, -, hc⟩ := meet_word hpd hv hj (List.mem_singleton_self _)
  rcases hc with ⟨rfl, -, -⟩ | ⟨hk, -⟩ | ⟨_, _, _, hop⟩
  · exact .inl ⟨0, ⟨s0.pc, y⟩, mt.1, by simp [ownAt, hrn, he, syncEvs, meetEv, env_meet, h1, h2, h3]⟩
  · refine .inr ⟨pre.length + 1, hk, 0, if ord then .strong .acquire .cta else .weak, mt.2.2, ?_⟩
    simp [ownAt, hrn, he, syncEvs, env_meet, h1, h2, h3]
  · cases hop

/-- **One issued record meets at a word**, where distinct counts have distinct words: a later record's meetings are
at a later count, past failed lines too (`valid_meets`, `later_meets`). -/
theorem meet_record {env : Env Reg Loc} (hinj : ∀ m m', env.meet m = env.meet m' → m = m') :
    ∀ {rs : List (StepOut Loc)} {s : TState Reg}, Prog.Later env s rs → ∀ {i i' k k' j j' : Nat} {l : Loc}
      {o o' : Offer} {y y' : Offers}, ((rs[i]?).bind fun r => (r.own[k]?).bind (·[j]?)) = some (.meet l o y) →
      ((rs[i']?).bind fun r => (r.own[k']?).bind (·[j']?)) = some (.meet l o' y') → i = i'
  | [], _, _, i, _, _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | r0 :: rs, s, ⟨z, s1, hv, hr⟩, i, i', k, k', j, j', l, o, o', y, y', h, h' => by
    -- a meeting of the first record and a later one at one word: counts `s.meets` and at least `s.meets + 1`
    have hlate : ∀ {q kq jq k0 j0 : Nat} {oq o0 : Offer} {yq y0 : Offers},
        (r0.own[k0]?).bind (·[j0]?) = some (.meet l o0 y0) →
        ((rs[q]?).bind fun r => (r.own[kq]?).bind (·[jq]?)) = some (.meet l oq yq) → False := by
      intro q kq jq k0 j0 oq o0 yq y0 h0 hq
      rcases hv with hv | ⟨-, rfl, -⟩
      · obtain ⟨m, hm1, -, hlm⟩ := (later_meets hr).2 l oq yq (meetIn_of_ownAt (rs := fun _ : Unit => rs) (t := ()) hq)
        obtain ⟨hl0, hlt⟩ := (valid_meets hv).2 l o0 y0 ⟨k0, j0, h0⟩
        have := hinj _ _ (hl0.symm.trans hlm)
        omega
      · simp at h0
    cases i with
    | zero =>
      cases i' with
      | zero => rfl
      | succ i' => exact (hlate (by simpa using h) (by simpa using h')).elim
    | succ i =>
      cases i' with
      | zero => exact (hlate (by simpa using h') (by simpa using h)).elim
      | succ i' => exact congrArg (· + 1) (meet_record hinj ⟨z, hr⟩ (by simpa using h) (by simpa using h'))

/-- **An arrival at a meeting word sharing its stage with a meeting there** is the stage's second event, and every
meeting of the record lies in that stage (`meet_word`). -/
theorem arrive_beside (hpd : d.paired = false) {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s0 s1 : TState Reg} {r : StepOut Loc}
    (hv : Valid ((ℓ.prog d).env t) s0 r s1) {k j j1 c w m : Nat} {sm u} {o : Offer} {y : Offers}
    (ha : (r.own[k]?).bind (·[j]?) = some (.acc ⟨[.meet c w m], .rmw sm .rendezvousArrive none u⟩))
    (hm : (r.own[k]?).bind (·[j1]?) = some (.meet (.meet c w m) o y)) :
    j = 1 ∧ ∀ (k' j' : Nat) (l : Loc) (o : Offer) (ins : Offers),
      (r.own[k']?).bind (·[j']?) = some (.meet l o ins) → k' = k := by
  obtain ⟨pre, _, _, _, _, -, -, -, hpos, hc⟩ := meet_word hpd hv ha (List.mem_singleton_self _)
  have hk := (hpos _ _ _ _ _ hm).1
  refine ⟨?_, fun k' j' l o ins h => (hpos _ _ _ _ _ h).1.trans hk.symm⟩
  rcases hc with ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨_, _, _, hop⟩
  · rfl
  · omega
  · cases hop

/-- **A lane arrives once beside its meeting at a word**: two arrivals of one thread at one meeting word, each in a stage
holding its record's meeting there, are one (one record meets at the word, `meet_record`; one stage of it, with one
arrival, `arrive_beside`). -/
theorem arrive_once (hpd : d.paired = false)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    {th : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j j1 i' k' j' j1' c w m : Nat}
    {s u s' u'} {o o' : Offer} {y y' : Offers}
    (ha : ownAt runs th i k j = some (.acc ⟨[.meet c w m], .rmw s .rendezvousArrive none u⟩))
    (hm : ownAt runs th i k j1 = some (.meet (.meet c w m) o y))
    (ha' : ownAt runs th i' k' j' = some (.acc ⟨[.meet c w m], .rmw s' .rendezvousArrive none u'⟩))
    (hm' : ownAt runs th i' k' j1' = some (.meet (.meet c w m) o' y')) : i = i' ∧ k = k' ∧ j = j' := by
  obtain rfl : i = i' := meet_record (fun a b h => by simpa [env_meet] using h) (hL th) hm hm'
  obtain ⟨r, s0, s1, hrn, hv, hj⟩ := ownAt_step hL ha
  obtain ⟨r', s0', s1', hrn', hv', hj'⟩ := ownAt_step hL ha'
  obtain rfl : r = r' := Option.some.inj (hrn.symm.trans hrn')
  have hm1 : (r.own[k]?).bind (·[j1]?) = some (.meet (.meet c w m) o y) := by simpa [ownAt, hrn] using hm
  have hm1' : (r.own[k']?).bind (·[j1']?) = some (.meet (.meet c w m) o' y') := by simpa [ownAt, hrn] using hm'
  obtain ⟨rfl, hall⟩ := arrive_beside hpd hv hj hm1
  obtain ⟨rfl, -⟩ := arrive_beside hpd hv' hj' hm1'
  exact ⟨rfl, (hall _ _ _ _ _ hm1').symm, rfl⟩

open Classical in
/-- **A counted word's arrivals are in time as in coherence**: an arrival coherence-before another precedes it in
execution precedence (`Exec.Before`), through the arrivals between, each reading every byte from its immediate
predecessor (`CountedFp.pred`) and an object step returning after the write it reads (`WaitRf`). -/
theorem arrive_before {I : Ids} {E : Type} {G : Exec I E} (hadm : G.Admitted) {l : I.Loc} (hC : G.Counted l)
    {A : Finset E} (hA : ∀ a, a ∈ A ↔ G.Arrival l a) : ∀ a ∈ A, ∀ b ∈ A, G.co a b → G.Before a b := by
  have hc : G.CountedFp [l] A := Exec.CountedFp.of_word hadm (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2)
    fun a ha => by
      obtain ⟨t, r, k, s, u, he⟩ := (hA a).1 ha
      exact ⟨t, r, k, s, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  suffices H : ∀ m, ∀ b ∈ A, (A.filter (G.co · b)).card = m → ∀ a ∈ A, G.co a b → G.Before a b from
    fun a ha b hb => H _ b hb rfl a ha
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro b hb hm a ha hab
  obtain ⟨t, r, k, s, u, he⟩ := (hA b).1 hb
  rcases hc.pred hadm hb with ⟨p, hpA, -, hall, hins, hpn⟩ | ⟨-, h0⟩
  · have hstep : G.Before p b := Relation.TransGen.single (.inr ⟨.inl (by
      simp [Exec.obj, Exec.acc?, he, Op.obj, Upd.obj]), l, hall l (by simp [Exec.In, Exec.fp, he, Ev.fp])⟩)
    have hmem : a ∈ insert p (A.filter (G.co · p)) := hins ▸ Finset.mem_filter.2 ⟨ha, hab⟩
    rcases Finset.mem_insert.1 hmem with rfl | hap
    · exact hstep
    · have hcard : (A.filter (G.co · b)).card = (A.filter (G.co · p)).card + 1 := by
        rw [hins, Finset.card_insert_of_notMem hpn]
      exact Relation.TransGen.trans (ih _ (by omega) p hpA rfl a ha (Finset.mem_filter.1 hap).2) hstep
  · exact absurd (Finset.mem_filter.2 ⟨ha, hab⟩) (h0 ▸ Finset.notMem_empty a)

end Lachesis.Warp
