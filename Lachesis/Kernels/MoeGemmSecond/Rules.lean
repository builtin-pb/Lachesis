import Kernels.MoeGemmSecond.Sim

/-! # One rule for each kind of line: single records

The lines that make none have the library's rules (`Proofs/Kit/Flow/Rules`).
-/

namespace Lachesis.MoeGemmSecond
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- Where the thread's shared memory is, among the pair's. -/
abbrev win {k : KLaunch} (t : Thread k) : Nat := t.1.val % 2 * 2 ^ 24

theorem Setup.text (h : Setup k d) (t : Thread k) : OfText (env k d t) line 1536 (win t) := ⟨h.code t, h.window t⟩

/-- A state at line `pc`, after `m` meetings and `cl` steps at the pair's barrier, with the registers `b`. -/
abbrev At (s : State) (pc m cl : Nat) (b : Regs) : Prop := Flow.At (Rest cl) s pc m b

/-- From there the thread makes the records of `F`, in at most `n` steps. -/
abbrev Go (k : KLaunch) (d : KDecoded) (t : Thread k) (n pc m cl : Nat) (b : Regs) (F : List Entry) : Prop := Flow.Go (env k d t) (fun _ _ => True) (script k d t) (Rest cl) n pc m b (some F)

section
variable {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry} {g : Guard Reg} {i : Instr Reg}

theorem At.clu {s : State} (hs : At s pc m cl b) : s.clu = cl := hs.rest

theorem Go.policy (h : Setup k d) {a : Src Reg} {v : Nat} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .policy a)) (ha : opd (win t) b a = some v) (hv : v % 2 ^ 64 ∈ cachePolicies)
    (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b F := by
  have hv' : (env k d t).policy (v % 2 ^ 64) = true := by change (cachePolicies.contains _ || _) = true; rw [List.contains_iff_mem.2 hv]; rfl
  refine .silent (pc' := pc + 1) (h.text t) hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, _, _, by simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hv', ↓reduceIte]; rfl⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hv', ↓reduceIte] at hc
  cases hc
  exact ⟨rfl, b, hs.next, cont⟩

theorem Go.prefetch (h : Setup k d) {a : Src Reg} {v : Nat} {mp : Mat} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .prefetchMap a)) (ha : opd (win t) b a = some v) (hv : v = mp.place)
    (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b F := by
  subst hv
  have hm : ((env k d t).tmap mp.place).isSome = true := by rw [h.tmap t mp]; rfl
  refine .silent (pc' := pc + 1) (h.text t) hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, _, _, by simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hm, true_or, ↓reduceIte]; rfl⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hm, true_or, ↓reduceIte] at hc
  cases hc
  exact ⟨rfl, b, hs.next, cont⟩

theorem adr_lead (c o : Nat) : adr (ld c) o = 0 * 2 ^ 24 + (1024 + o) := by rw [adr_eq]; unfold ld; omega
theorem adr_own (c o : Nat) : adr c o = c % 2 * 2 ^ 24 + (1024 + o) := by rw [adr_eq, Nat.add_assoc]
theorem mapaLead (h : Setup k d) {o : Nat} (ho : o < 213820) : (env k d t).mapa (adr t.1 o) 0 = some (adr (ld t.1) o) := by
  rw [adr_lead, adr_own]
  exact h.mapa t (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho 1024) (by decide)) Nat.two_pos

/-- `mapa` to the pair's first block. -/
theorem Go.mapa (h : Setup k d) {x v v' : Nat} {a a' : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .mapa x a a')) (ha : opd (win t) b a = some v) (h0 : opd (win t) b a' = some 0) (hv : (env k d t).mapa v 0 = some v')
    (cont : Go k d t n (pc + 1) m cl ((x, v') :: b) F) : Go k d t (n + 1) pc m cl b F := by
  refine .silent (pc' := pc + 1) (h.text t) hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, _, _, by simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) h0, Option.bind_eq_bind, Option.bind_some, hv]; rfl⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) h0, Option.bind_eq_bind, Option.bind_some, hv] at hc
  cases hc
  exact ⟨rfl, _, (hs.set _ _).next, cont⟩

/-! ## Records -/

/-- A line that makes the next entry's record. -/
theorem Go.act (h : Setup k d) {i : Instr Reg} {ph q mm : Nat} {a : Act} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, i)) (hm : mm = m)
    (can : ∀ s, At s pc m cl b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m cl b → Took (env k d t) s i r z → Shape k d t.1 (wp t) (ln t) m a r ∧ (Bad a r → r.fails = true) ∧
      (Right t.1 (wp t) m a r → Did k d t.1 (wp t) (ln t) m a r ∧ ∃ pc' cl' b', At z pc' (m + a.meets) cl' b' ∧ Go k d t n pc' (m + a.meets) cl' b' F)) :
    Go k d t (n + 1) pc m cl b (⟨ph, q, mm, a⟩ :: F) := by
  subst hm
  refine .step (h.text t) hp hc can fun s r z hs ht _ => ?_
  obtain ⟨h1, hb, h2⟩ := did s r z hs ht
  by_cases ho : Right t.1 (wp t) mm a r
  · obtain ⟨hd, pc', cl', b', hz, cont⟩ := h2 ho
    rw [hz.mt]
    exact .inl ⟨some ⟨ph, q, mm, a⟩, some F, pc', b', Rest cl', ⟨F, rfl, rfl, hd, ho, rfl, .inl rfl⟩, hz, cont⟩
  · exact .inr ⟨some ⟨ph, q, mm, a⟩, ⟨F, rfl⟩, rfl, h1, ho, hb⟩

/-- A line that is no meeting. -/
theorem Go.one (h : Setup k d) {i : Instr Reg} {ph q mm : Nat} {a : Act} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, i)) (hm : mm = m) (hsite : a.site = none)
    (can : ∀ s, At s pc m cl b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m cl b → Took (env k d t) s i r z → Did k d t.1 (wp t) (ln t) m a r ∧ ∃ b', At z (pc + 1) m cl b' ∧ Go k d t n (pc + 1) m cl b' F) :
    Go k d t (n + 1) pc m cl b (⟨ph, q, mm, a⟩ :: F) := by
  have hz : a.meets = 0 := by rw [Act.meets, hsite]; rfl
  refine .act h hp hc hm can fun s r z hs ht => ?_
  obtain ⟨hd, b', hz', cont⟩ := did s r z hs ht
  rw [hz]
  exact ⟨.plain hsite hd, fun hb => (by rw [Bad, hsite] at hb; cases hb.1), fun _ => ⟨hd, _, _, b', hz', cont⟩⟩

theorem Go.fence (h : Setup k d) {ph q mm : Nat} {f : Fence} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .fence f)) (hm : mm = m)
    (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .fence f⟩ :: F) := by
  refine .one h hp hc hm rfl (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  cases hc
  exact ⟨.fence, ⟨_, hs.next, cont⟩⟩

theorem Go.commitG (h : Setup k d) {ph q mm : Nat} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .groupCommit true)) (hm : mm = m)
    (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .commitG⟩ :: F) := by
  refine .one h hp hc hm rfl (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  cases hc
  exact ⟨.commitG, ⟨_, hs.next, cont⟩⟩

theorem Go.waitRead (h : Setup k d) {ph q mm : Nat} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .asyncWait (.groupRead 1))) (hm : mm = m)
    (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .waitRead⟩ :: F) := by
  refine .one h hp hc hm rfl (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  cases hc
  exact ⟨.waitRead, ⟨_, hs.next, cont⟩⟩

theorem eight {c o : Nat} (h : Setup k d) (t : Thread k) (hc : c = t.1) (ho : o + 8 ≤ smBytes) (ha : o % 8 = 0) : (env k d t).mbar (.sp .shared) (adr c o) = some (mb c o) := by
  subst hc; rw [mb, by_]; exact h.bytesOwn t ho (by decide) ha (by decide)
theorem eightB {c o : Nat} (h : Setup k d) (t : Thread k) (hc : ld c = ld t.1) (ho : o + 8 ≤ smBytes) (ha : o % 8 = 0) : (env k d t).mbar .cluster (adr c o) = some (mb c o) := by
  rw [mb, by_]; exact h.bytesBoth t hc ho (by decide) ha (by decide)

theorem Go.init (h : Setup k d) {ph q mm o o' cnt cnt' v : Nat} {a c : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .mbInit a c)) (hm : mm = m)
    (ha : opd (win t) b a = some (adr t.1 o)) (hb : opd (win t) b c = some v) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (hv : ∃ n : MbCount, mbCount (v % 2 ^ 32) = some n ∧ n.1 = cnt) (e : o' = o) (e' : cnt' = cnt)
    (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .init o' cnt'⟩ :: F) := by
  subst e e'
  obtain ⟨u, hu, hu'⟩ := hv
  have he := eight h t rfl ho.1 ho.2
  have key : ∀ s : State, At s pc m cl b → ∀ told pick, Instr.step (env k d t) s told pick (.mbInit a c) = some (⟨[[.acc ⟨mb t.1 o', .fresh u⟩]], []⟩, s.adv) := fun s hs _ _ => by
    have h1 := hs.kn.opd (h.text t) ha
    have h2 := hs.kn.opd (h.text t) hb
    change ((s.val (env k d t) a).bind fun x => ((env k d t).mbar (.sp .shared) x).bind fun l => (s.val (env k d t) c).bind fun y => (mbCount (y % 2 ^ 32)).bind fun c => some ((⟨[[.acc ⟨l, .fresh c⟩]], []⟩ : Rec), s.adv)) = _
    rw [h1, Option.bind_some, he, Option.bind_some, h2, Option.bind_some, hu, Option.bind_some]
  refine .one h hp hc hm rfl (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hc))
  exact ⟨.init _ hu', ⟨_, hs.next, cont⟩⟩

theorem Go.wait (h : Setup k d) {ph q mm o o' x v : Nat} {a p u : Src Reg} {sc : Scope} {od : Bool} (hp : Nat.blt pc 1536 = true)
    (hc : line pc = (none, .waitLoop .acquire sc x a .parity p [] x false (some u))) (hm : mm = m) (ha : opd (win t) b a = some (adr t.1 o)) (hb : opd (win t) b p = some v) (hu : (opd (win t) b u).isSome)
    (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o) (hv : Phase.odd .parity v = od) (cont : Go k d t n (pc + 1) m cl ((x, 1) :: b) F) :
    Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .wait o' od sc⟩ :: F) := by
  subst e hv
  obtain ⟨u', hu⟩ := Option.isSome_iff_exists.1 hu
  have he := eight h t rfl ho.1 ho.2
  have key : ∀ s : State, At s pc m cl b → ∀ told pick, Instr.step (env k d t) s told pick (.waitLoop .acquire sc x a .parity p [] x false (some u)) =
      some (⟨[[.acc ⟨mb t.1 o', .read (.strong .relaxed sc) (.test (.parity (Phase.odd .parity v))) (told.own 0)⟩], [.acc ⟨mb t.1 o', .read (.strong .acquire sc) (.wait (.parity (Phase.odd .parity v))) (told.own 1)⟩]], []⟩, (s.set x 1).adv) := fun s hs told pick => by
    have h1 := hs.kn.opd (h.text t) ha
    have h2 := hs.kn.opd (h.text t) hb
    have h3 := hs.kn.opd (h.text t) hu
    have e2 : (Exits (env k d t) x false (s.set x 1) && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true := by simp [Exits, Guard.eval, TState.val, TState.set]
    change ((s.val (env k d t) a).bind fun A => ((env k d t).mbar (.sp .shared) A).bind fun l => ((s.val (env k d t) u).map some).bind fun _ => (some (s.set x 1)).bind fun s1 =>
      (guard ((Exits (env k d t) x false s1 && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true) : Option Unit).bind fun _ => (s.val (env k d t) p).bind fun B =>
        some ((⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test (.parity (Phase.odd .parity B))) (told.own 0)⟩], [.acc ⟨l, .read (.strong .acquire sc) (.wait (.parity (Phase.odd .parity B))) (told.own 1)⟩]], []⟩ : Rec), s1.adv)) = _
    rw [h1, Option.bind_some, he, Option.bind_some, h3, Option.map_some, Option.bind_some, Option.bind_some, e2, h2]; rfl
  refine .one h hp hc hm rfl (fun s hs => ⟨(.all), .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hc))
  exact ⟨.wait, ⟨_, (hs.set _ _).next, cont⟩⟩

theorem Go.arrive (h : Setup k d) {ph q mm c c' o o' x tx tx' : Nat} {w : Win} {a e : Src Reg} {sc : Scope} (hp : Nat.blt pc 1536 = true)
    (hc : line pc = (none, .arrive (.strong (.relaxed, .release) sc) w x a (.imm 1) e)) (hm : mm = m) (hw : (w = .sp .shared ∧ c = t.1) ∨ (w = .cluster ∧ ld c = ld t.1)) (ha : opd (win t) b a = some (adr c o)) (hb : opd (win t) b e = some tx)
    (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e1 : c' = c) (e2 : o' = o) (e3 : tx' = tx % 2 ^ 32) (cont : ∀ v, Go k d t n (pc + 1) m cl ((x, v) :: b) F) :
    Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .arrive c' o' tx' sc⟩ :: F) := by
  subst e1 e2 e3
  have hl : (env k d t).mbar w (adr c' o') = some (mb c' o') := by
    rcases hw with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
    · exact eight h t hq ho.1 ho.2
    · exact eightB h t hq ho.1 ho.2
  have key : ∀ s : State, At s pc m cl b → ∀ told pick, Instr.step (env k d t) s told pick (.arrive (.strong (.relaxed, .release) sc) w x a (.imm 1) e) =
      some (⟨[[.acc ⟨mb c' o', .rmw (.strong (.relaxed, .release) sc) (.mb 1 ((tx % 2 ^ 32 : Nat))) (some .ret) (told.own 0)⟩]], []⟩, (s.set x (Phase.state (told.own 0) (pick.num 0))).adv) := fun s hs told pick => by
    have h1 := hs.kn.opd (h.text t) ha
    have h2 := hs.kn.opd (h.text t) hb
    change ((s.val (env k d t) a).bind fun A => ((env k d t).mbar w A).bind fun l => (some 1).bind fun k1 => (mbCount (k1 % 2 ^ 32)).bind fun c => (s.val (env k d t) e).bind fun B =>
      some ((⟨[[.acc ⟨l, .rmw (.strong (.relaxed, .release) sc) (.mb c.1 ((B % 2 ^ 32 : Nat))) (some .ret) (told.own 0)⟩]], []⟩ : Rec), (s.set x (Phase.state (told.own 0) (pick.num 0))).adv)) = _
    rw [h1, Option.bind_some, hl, Option.bind_some, Option.bind_some, show mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ from rfl, Option.bind_some, h2, Option.bind_some]
  refine .one h hp hc hm rfl (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hc))
  exact ⟨.arrive, ⟨_, (hs.set _ _).next, cont _⟩⟩

theorem four {o : Nat} (h : Setup k d) (t : Thread k) (ho : o + 4 ≤ smBytes) (ha : o % 4 = 0) : (env k d t).bytes (.sp .shared) 4 4 (adr t.1 o) = some (by_ t.1 o 4) := by
  rw [by_]; exact h.bytesOwn t ho (by decide) ha (by decide)

theorem Go.lds (h : Setup k d) {ph q mm o x : Nat} {f : Nat → Nat} {a : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .ld .weak (.sp .shared) 4 [x] a)) (hm : mm = m) (ha : opd (win t) b a = some (adr t.1 o))
    (ho : o + 4 ≤ smBytes ∧ o % 4 = 0) (e : f (ln t) = o) (cont : ∀ v, Go k d t n (pc + 1) m cl ((x, v) :: b) F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .ld f⟩ :: F) := by
  subst e
  have he := four h t ho.1 ho.2
  refine .one h hp hc hm rfl (fun s hs => let ⟨r, z, hv⟩ := progress_ld (hs.fetch (h.text t) hp hc) (hs.kn.opd (h.text t) ha) (by rw [List.length_singleton, Env.elems_one, he]; rfl); let ⟨c, p, h⟩ := took (hs.fetch (h.text t) hp hc) rfl hv; ⟨c, p, r, z, h⟩) fun s r z hs hr => ?_
  obtain ⟨l, u, v, rfl, hf, hrd, rfl⟩ := valid_ld (hs.fetch (h.text t) hp hc) (valid_of (hs.fetch (h.text t) hp hc) hr.choose_spec.choose_spec)
  rw [TState.num_of_val (hs.kn.opd (h.text t) ha), he] at hf
  cases hf
  exact ⟨.ld, ⟨_, (hs.set _ _).next, cont v⟩⟩

theorem mem_met {c w m site arg : Nat} {o : Bool} {told : Told} {st} (hs : st ∈ met c w m site arg o told) {o' ins} : Ev.meet (.meet c w full m) o' ins ∈ st ↔ st = (met c w m site arg o told).head (by simp [met]) ∧ o' = ⟨site, arg⟩ ∧ ins = told.ins := by
  simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp [met]

end
end Lachesis.MoeGemmSecond
