import Kernels.FA4Causal.Rules
import Proofs.Kit.Input

/-! # The lines of one thread that make a record, but for copies, products and meetings -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m tt j s : Nat} {b : Regs} {F : List Entry}

/-- A line that is no meeting, by its step. -/
theorem Go.does (h : Setup k d q) {i : Instr Reg} {x : Entry} {R : Told → Pick → Rec} {f : Told → Pick → State → State} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : x.act.site = none)
    (key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick i = some (R told pick, f told pick s))
    (did : ∀ told pick, Did k q t.1 (wp t) (ln t) m x.act (R told pick)) (hz : ∀ s told pick, At s pc m b → Heeds x.act (R told pick) → ∃ b', At (f told pick s) (pc + 1) m b' ∧ Go k d q t n (pc + 1) m b' F) :
    Go k d q t (n + 1) pc m b (x :: F) :=
  .one h hp hc hsite (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨told, pick, hr⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
    exact ⟨did _ _, hz s told pick hs⟩

theorem eightOwn {c o : Nat} {w : Win} (h : Setup k d q) (t : Thread k) (hw : w = .sp .shared ∨ w = .cluster) (hc : c = t.1) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) : (env k d t).mbar w (adr o) = some (mb c o) := by
  subst hc; rw [mb, by_]; exact h.bytesOwn t hw ho.1 (by decide) ho.2 (by decide)
theorem fourOwn {o : Nat} (h : Setup k d q) (t : Thread k) (ho : o + 4 ≤ smBytes ∧ o % 4 = 0) : (env k d t).bytes (.sp .shared) 4 4 (adr o) = some (by_ t.1 o 4) := by
  rw [by_]; exact h.bytesOwn t (.inl rfl) ho.1 (by decide) ho.2 (by decide)
/-- `c` words or longer items of `w` bytes, side by side. -/
theorem elems_own {o w c : Nat} (h : Setup k d q) (t : Thread k) (ho : o + w * c ≤ smBytes ∧ o % (w * c) = 0) (h0 : 0 < w * c) (hw : 1024 % (w * c) = 0) :
    (env k d t).elems (.sp .shared) w c (adr o) = some ((List.range c).map fun i => by_ t.1 (o + w * i) w) := by
  have h16 := h.own t (.inl rfl) (show o < smBytes by omega) ho.2 hw
  change ((guard (((env k d t).locate (.sp .shared) (w * c) (adr o)).isSome = true) : Option Unit).bind fun _ => (List.range c).mapM fun i => (List.range w).mapM fun j => (env k d t).locate (.sp .shared) 1 (adr o + i * w + j)) = _
  rw [h16, show (guard ((some (sm t.1 o)).isSome = true) : Option Unit) = some () from rfl, Option.bind_some]
  refine mapM_all fun i hi => ?_
  rw [by_]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hi hj
  have : w * i + j < w * c := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (Nat.mul_le_mul_left w hi)
  rw [adr_add, adr_add, Nat.mul_comm i w]
  exact h.own t (.inl rfl) (by omega) (Nat.mod_one _) (Nat.mod_one _)

theorem Go.fence (h : Setup k d q) {f : Fence} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .fence f)) (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .fence f⟩ :: F) := by
  exact .does h (R := fun _ _ => _) (f := fun _ _ s => s.adv) hp hc rfl (fun _ _ _ _ => rfl) (fun _ _ => .fence) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
theorem Go.commitG (h : Setup k d q) (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .groupCommit true)) (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .commitG⟩ :: F) := by
  exact .does h (R := fun _ _ => _) (f := fun _ _ s => s.adv) hp hc rfl (fun _ _ _ _ => rfl) (fun _ _ => .commitG) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
theorem Go.waitRead (h : Setup k d q) {g : Nat} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .asyncWait (.groupRead g))) (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .waitRead g⟩ :: F) := by
  exact .does h (R := fun _ _ => _) (f := fun _ _ s => s.adv) hp hc rfl (fun _ _ _ _ => rfl) (fun _ _ => .waitRead) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
theorem Go.init (h : Setup k d q) {o o' cnt cnt' : Nat} {a c : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .mbInit a c)) (ha : opd 0 b a = some (adr o)) (hb : opd 0 b c = some cnt) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0)
    (hv : 0 < cnt ∧ cnt ≤ 512) (e : o' = o) (e' : cnt' = cnt) (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .init o' cnt'⟩ :: F) := by
  subst e e'
  have hu : mbCount (cnt' % 2 ^ 32) = some ⟨cnt', by omega⟩ := by rw [Nat.mod_eq_of_lt (by omega), mbCount, dite_eq_left (by omega)]
  refine .does h (R := fun _ _ => ⟨[[.acc ⟨mb t.1 o', .fresh ⟨cnt', by omega⟩⟩]], []⟩) (f := fun _ _ s => s.adv) hp hc rfl (fun s hs _ _ => ?_) (fun _ _ => .init _ rfl) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, eightOwn h t (.inl rfl) rfl ho, hu, Option.bind_eq_bind, Option.bind_some]; rfl
theorem Go.wait (h : Setup k d q) {o o' x v : Nat} {a p u : Src Reg} {od : Bool} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .waitLoop .acquire .cta x a .parity p [] x false (some u)))
    (ha : opd 0 b a = some (adr o)) (hb : opd 0 b p = some v) (hu : (opd 0 b u).isSome) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o) (hv : Phase.odd .parity v = od) (cont : Go k d q t n (pc + 1) m ((x, 1) :: b) F) :
    Go k d q t (n + 1) pc m b (⟨tt, j, s, .wait o' od⟩ :: F) := by
  subst e hv
  obtain ⟨u', hu⟩ := Option.isSome_iff_exists.1 hu
  have he := eightOwn h t (.inl rfl) rfl ho
  refine .does h (R := fun told _ => ⟨[[.acc ⟨mb t.1 o', .read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity v))) (told.own 0)⟩], [.acc ⟨mb t.1 o', .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity v))) (told.own 1)⟩]], []⟩)
    (f := fun _ _ s => (s.set x 1).adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .wait) fun s _ _ hs _ => ⟨_, (hs.set _ _).next, cont⟩
  have h1 := hs.kn.opd (h.text t) ha
  have h2 := hs.kn.opd (h.text t) hb
  have h3 := hs.kn.opd (h.text t) hu
  have e2 : (Exits (env k d t) x false (s.set x 1) && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true := by simp [Exits, Guard.eval, TState.val, TState.set]
  change ((s.val (env k d t) a).bind fun A => ((env k d t).mbar (.sp .shared) A).bind fun l => ((s.val (env k d t) u).map some).bind fun _ => (some (s.set x 1)).bind fun s1 =>
    (guard ((Exits (env k d t) x false s1 && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true) : Option Unit).bind fun _ => (s.val (env k d t) p).bind fun B =>
      some ((⟨[[.acc ⟨l, .read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity B))) (told.own 0)⟩], [.acc ⟨l, .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity B))) (told.own 1)⟩]], []⟩ : Rec), s1.adv)) = _
  rw [h1, Option.bind_some, he, Option.bind_some, h3, Option.map_some, Option.bind_some, Option.bind_some, e2, h2]; rfl
theorem Go.arrive (h : Setup k d q) {o o' x tx tx' : Nat} {w : Win} {a c e : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .arrive (.strong (.relaxed, .release) .cta) w x a c e)) (hw : w = .sp .shared ∨ w = .cluster)
    (ha : opd 0 b a = some (adr o)) (h1 : opd 0 b c = some 1) (hb : opd 0 b e = some tx) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e2 : o' = o) (e3 : tx' = tx) (ht : tx < 2 ^ 32) (cont : ∀ v, Go k d q t n (pc + 1) m ((x, v) :: b) F) :
    Go k d q t (n + 1) pc m b (⟨tt, j, s, .arrive o' tx'⟩ :: F) := by
  subst e2 e3
  refine .does h (R := fun told _ => ⟨[[.acc ⟨mb t.1 o', .rmw (.strong (.relaxed, .release) .cta) (.mb 1 (tx' : Nat)) (some .ret) (told.own 0)⟩]], []⟩)
    (f := fun told pick s => (s.set x (Phase.state (told.own 0) (pick.num 0))).adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .arrive) fun s _ _ hs _ => ⟨_, (hs.set _ _).next, cont _⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) h1, hs.kn.opd (h.text t) hb, eightOwn h t hw rfl ho, show mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ from rfl, Option.bind_eq_bind, Option.bind_some, Nat.mod_eq_of_lt ht]; rfl
theorem Go.commit (h : Setup k d q) {o o' : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .commit a none)) (ha : opd 0 b a = some (adr o)) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o)
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .commit o'⟩ :: F) := by
  subst e
  refine .does h (R := fun told _ => ⟨[[.issue .commit]], [[.signal (mb t.1 o') (.mb 1 0) (told.unit 0 0)]]⟩) (f := fun _ _ s => s.adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .commit) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
  simp [Instr.step, hs.kn.opd (h.text t) ha, eightOwn h t (.inr rfl) rfl ho]
/-- The request to the scheduler. -/
theorem Go.ask (h : Setup k d q) {a a' : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .tryCancel a a' true)) (ha : opd 0 b a = some (adr answerAt)) (hb : opd 0 b a' = some (adr answered))
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .ask⟩ :: F) := by
  have w : (env k d t).dests (.sp .shared) (some (env k d t).everyCta) = [(.cluster, fun n => (guard ((env k d t).locate (.sp .shared) 1 n).isSome : Option Unit).bind fun _ => (env k d t).mapa n 0)] := by
    have m0 : ∀ r < 32, (env k d t).mapa (env k d t).window r = if r = 0 then some 0 else none := fun r _ => by
      rw [h.window]
      change mapaOf (PTX.vol k.cluster) _ _ = _
      rw [h.vol, mapaOf]
      by_cases e : r = 0
      · subst e; simp
      · simp [e]
    have e : (env k d t).everyCta = 1 := by
      unfold Env.everyCta
      rw [List.filter_congr (q := fun r => r == 0) fun r hr => by rw [m0 r (List.mem_range.1 hr)]; by_cases e : r = 0 <;> simp [e]]
      rfl
    rw [e]; rfl
  have own {o : Nat} (ho : o < smBytes) : ((guard ((env k d t).locate (.sp .shared) 1 (adr o)).isSome : Option Unit).bind fun _ => (env k d t).mapa (adr o) 0) = some (adr o) := by
    rw [h.own t (.inl rfl) ho (Nat.mod_one _) (Nat.mod_one _), h.mapa t (by rw [adr_eq]; have : smBytes = 232448 := rfl; omega)]; rfl
  have h16 : (env k d t).bytes .cluster 16 16 (adr answerAt) = some (by_ t.1 answerAt 16) := by rw [by_]; exact h.bytesOwn t (.inr rfl) (by decide) (by decide) (by decide) (by decide)
  have h8 := eightOwn h t (o := answered) (.inr rfl) rfl (by decide)
  refine .does h (R := fun told pick => ⟨[[.issue (.tryCancel (pick.num 0))]], [[⟨by_ t.1 answerAt 16, .write .weak (pick.num 0)⟩, .signal (mb t.1 answered) (.mb 0 (-16)) (told.unit 0 0)]]⟩) (f := fun _ _ s => s.adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .ask) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
  simp [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, w, own (show answerAt < smBytes by decide), own (show answered < smBytes by decide), h16, h8]
/-- The answer, in two registers. -/
theorem Go.told (h : Setup k d q) {r x y : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .ld .weak (.sp .shared) 8 [x, y] a)) (hxy : x ≠ y) (ha : opd 0 b a = some (adr answerAt))
    (cont : Go k d q t n (pc + 1) m ((y, r / 2 ^ 64 % 2 ^ 64) :: (x, r % 2 ^ 64) :: b) F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .told r⟩ :: F) := by
  have he : (env k d t).elems (.sp .shared) 8 2 (adr answerAt) = some [by_ t.1 answerAt 8, by_ t.1 (answerAt + 8) 8] := elems_own h t (o := answerAt) (by decide) (by decide) (by decide)
  refine .does h (R := fun told _ => ⟨[[.acc ⟨by_ t.1 answerAt 8, .read .weak .ret (told.own 0)⟩, .acc ⟨by_ t.1 (answerAt + 8) 8, .read .weak .ret (told.own 1)⟩]], []⟩)
    (f := fun told pick s => ((s.set x ((told.own 0).loaded 8 (pick.num 0))).set y ((told.own 1).loaded 8 (pick.num 1))).adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .told) fun s told pick hs hh => ⟨_, ((hs.set _ _).set _ _).next, ?_⟩
  · simp only [Instr.step, loadStep, hs.kn.opd (h.text t) ha, List.length_cons, List.length_nil, Nat.zero_add, he, Option.bind_eq_bind, Option.bind_some]; rfl
  · obtain ⟨u, hu, h0⟩ := hh 0 _ _ rfl
    obtain ⟨u', hu', h1⟩ := hh 1 _ _ rfl
    rw [hu, hu', Val.loaded, Val.loaded, h0, h1]; simpa using cont
theorem Go.handle (h : Setup k d q) {x : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .ld .weak (.sp .shared) 4 [x] a)) (ha : opd 0 b a = some (adr handleAt)) (cont : Go k d q t n (pc + 1) m ((x, 0) :: b) F) :
    Go k d q t (n + 1) pc m b (⟨tt, j, s, .handle⟩ :: F) := by
  refine .does h (R := fun told _ => ⟨[[.acc ⟨by_ t.1 handleAt 4, .read .weak .ret (told.own 0)⟩]], []⟩) (f := fun told pick s => (s.set x ((told.own 0).loaded 4 (pick.num 0))).adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .handle) fun s told pick hs hh => ⟨_, (hs.set _ _).next, ?_⟩
  · simp only [Instr.step, loadStep, hs.kn.opd (h.text t) ha, List.length_singleton, Env.elems_one, fourOwn h t (o := handleAt) (by decide), Option.bind_eq_bind, Option.bind_some, Option.map_some]; rfl
  · obtain ⟨u, hu, h0⟩ := hh _ (.head _) _ _ (.head _)
    rw [hu, Val.loaded, h0]; exact cont
theorem Go.ld (h : Setup k d q) {o x : Nat} {f : Nat → Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .ld .weak (.sp .shared) 4 [x] a)) (ha : opd 0 b a = some (adr o)) (ho : o + 4 ≤ smBytes ∧ o % 4 = 0) (e : f (ln t) = o)
    (cont : ∀ v, Go k d q t n (pc + 1) m ((x, v) :: b) F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .ld f⟩ :: F) := by
  subst e
  refine .does h (R := fun told _ => ⟨[[.acc ⟨by_ t.1 (f (ln t)) 4, .read .weak .ret (told.own 0)⟩]], []⟩) (f := fun told pick s => (s.set x ((told.own 0).loaded 4 (pick.num 0))).adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .ld) fun s told pick hs _ => ⟨_, (hs.set _ _).next, cont _⟩
  simp only [Instr.step, loadStep, hs.kn.opd (h.text t) ha, List.length_singleton, Env.elems_one, fourOwn h t ho, Option.bind_eq_bind, Option.bind_some, Option.map_some]; rfl
theorem Go.st (h : Setup k d q) {o : Nat} {f : Nat → Nat} {a x : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .st .weak (.sp .shared) 4 a [x])) (ha : opd 0 b a = some (adr o)) (hx : (opd 0 b x).isSome) (ho : o + 4 ≤ smBytes ∧ o % 4 = 0)
    (e : f (ln t) = o) (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .st f⟩ :: F) := by
  subst e
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
  refine .does h (R := fun told _ => ⟨[[.acc ⟨by_ t.1 (f (ln t)) 4, .write .weak (v % 2 ^ (8 * 4))⟩]], []⟩) (f := fun _ _ s => s.adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .st) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
  simp [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hv, Env.elems_one, fourOwn h t ho]
theorem Go.stv (h : Setup k d q) {o : Nat} {f : Nat → Nat} {a : Src Reg} {xs : List (Src Reg)} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .st .weak (.sp .shared) 4 a xs)) (hl : xs.length = 4) (ha : opd 0 b a = some (adr o)) (hx : (vals 0 b xs).isSome)
    (ho : o + 16 ≤ smBytes ∧ o % 16 = 0) (e : f (ln t) = o) (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .stv f⟩ :: F) := by
  subst e
  obtain ⟨vs, hv⟩ := Option.isSome_iff_exists.1 hx
  have hn : vs.length = 4 := by
    rw [← hl]; clear hl hc hx
    induction xs generalizing vs with
    | nil => cases hv; rfl
    | cons a as ih =>
      unfold vals at hv
      split at hv
      · rename_i h2; cases hv; exact congrArg (· + 1) (ih _ h2)
      · cases hv
  refine .does h (R := fun told _ => ⟨[((List.range 4).zip (vs.map (· % 2 ^ (8 * 4)))).map fun (i, v) => .acc ⟨by_ t.1 (f (ln t) + 4 * i) 4, .write .weak v⟩], []⟩) (f := fun _ _ s => s.adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .stv (by simpa using hn)) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opds (h.text t) hv, hl, elems_own h t (w := 4) (c := 4) ho (by decide) (by decide), Option.bind_eq_bind, Option.bind_some]
  simp [List.zip_map_left, List.zip_map_right, Function.comp_def]
/-- A log-sum-exp, where the row is one of the tile's queries. -/
theorem Go.stl (h : Setup k d q) {v hh bb r : Nat} {a x : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .st .weak (.sp .global) 4 a [x])) (ha : opd 0 b a = some v) (hv : v = q.lse + 4 * ((bb * q.heads + hh) * q.queries + r)) (hx : (opd 0 b x).isSome)
    (hr : r < q.queries ∧ hh < q.heads ∧ bb < q.batches) (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .stl hh bb r⟩ :: F) := by
  subst hv
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨g, hg, hg'⟩ : ∃ g, (env k d t).bytes (.sp .global) 4 4 (q.lse + 4 * ((bb * q.heads + hh) * q.queries + r)) = some g ∧ (g.length = 4 ∧ ∀ (j : Nat) l, g[j]? = some l → k.allocLoc 1 (q.lse + 4 * ((bb * q.heads + hh) * q.queries + r) + j) = some l) := by
    obtain ⟨-, ⟨A, hA, h1, h2⟩, h4, -⟩ := h.host.outputs
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
    have dis := fun j B hB (hne : j ≠ i) => h.admits.apart j i B A hB hi hne
    have le : 4 * ((bb * q.heads + hh) * q.queries + r) + 4 ≤ q.lseSize := by
      have e1 : (bb + 1) * q.heads ≤ q.batches * q.heads := Nat.mul_le_mul_right _ hr.2.2
      have e2 : (bb * q.heads + hh + 1) * q.queries ≤ q.batches * q.heads * q.queries := Nat.mul_le_mul_right _ (by rw [Nat.add_one_mul] at e1; omega)
      rw [Nat.add_one_mul] at e2
      rw [show q.lseSize = 4 * (q.batches * q.heads * q.queries) by unfold Call.lseSize; ring]; omega
    generalize (bb * q.heads + hh) * q.queries + r = D at le ⊢
    have at_ : ∀ al j, 0 < al → (q.lse + 4 * D + j) % al = 0 → j + al ≤ 4 → k.allocLoc al (q.lse + 4 * D + j) = some (.heap i (q.lse + 4 * D + j - A.base)) := fun al j h0 ha hj =>
      Front.allocLoc_eq k hi (by omega) (by omega) ha h0 dis
    have h0 := at_ 4 0 (by decide) (by omega) (by decide)
    refine ⟨(List.range 4).map fun j => .heap i (q.lse + 4 * D + j - A.base), ?_, by simp, fun j l hl => ?_⟩
    · simp only [Env.bytes, h.global t, show k.allocLoc 4 (q.lse + 4 * D) = _ from h0, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      exact mapM_all fun j hj => at_ 1 j (by decide) (Nat.mod_one _) (by have := List.mem_range.1 hj; omega)
    · simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.getElem_range] at hl
      obtain ⟨_, ⟨hj, rfl⟩, rfl⟩ := hl
      exact at_ 1 _ (by decide) (Nat.mod_one _) (by have := hj; simp at this; omega)
  refine .does h (R := fun told _ => ⟨[[.acc ⟨g, .write .weak (u % 2 ^ (8 * 4))⟩]], []⟩) (f := fun _ _ s => s.adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .stl hg') fun s _ _ hs _ => ⟨b, hs.next, cont⟩
  simp [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hu, Env.elems_one, hg]
end Lachesis.FA4Causal
