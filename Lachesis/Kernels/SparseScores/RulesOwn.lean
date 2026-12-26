import Kernels.SparseScores.Rules
import Proofs.Kit.Input

/-! # The lines of one thread that make a record, but for copies, products and meetings -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m ph q mm : Nat} {b : Regs} {F : List Entry}

/-- A line that is no meeting, by its step. -/
theorem Go.does (h : Setup k d) {i : Instr Reg} {a : Act} {R : Told → Pick → Rec} {f : Told → Pick → State → State} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, i)) (hm : mm = m) (hsite : a.site = none)
    (key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick i = some (R told pick, f told pick s))
    (did : ∀ told pick, Did k t.1 (wp t) (ln t) m a (R told pick)) (hz : ∀ s told pick, At s pc m b → ∃ b', At (f told pick s) (pc + 1) m b' ∧ Go k d t n (pc + 1) m b' F) :
    Go k d t (n + 1) pc m b (⟨ph, q, mm, a⟩ :: F) :=
  .one h hp hc hm hsite (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨told, pick, hr⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
    exact ⟨did _ _, hz s told pick hs⟩

theorem eightOwn {c o : Nat} {w : Win} (h : Setup k d) (t : Thread k) (hw : w = .sp .shared ∨ w = .cluster) (hc : c = t.1) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) : (env k d t).mbar w (adr o) = some (mb c o) := by
  subst hc; rw [mb, by_]; exact h.bytesOwn t hw ho.1 (by decide) ho.2 (by decide)
theorem fourOwn {o : Nat} (h : Setup k d) (t : Thread k) (ho : o + 4 ≤ smBytes ∧ o % 4 = 0) : (env k d t).bytes (.sp .shared) 4 4 (adr o) = some (by_ t.1 o 4) := by
  rw [by_]; exact h.bytesOwn t (.inl rfl) ho.1 (by decide) ho.2 (by decide)
/-- `c` words or longer items of `w` bytes, side by side. -/
theorem elems_own {o w c : Nat} (h : Setup k d) (t : Thread k) (ho : o + w * c ≤ smBytes ∧ o % (w * c) = 0) (h0 : 0 < w * c) (hw : 1024 % (w * c) = 0) :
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

theorem Go.fence (h : Setup k d) {f : Fence} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .fence f)) (hm : mm = m) (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .fence f⟩ :: F) := by
  exact .does h (R := fun _ _ => _) (f := fun _ _ s => s.adv) hp hc hm rfl (fun _ _ _ _ => rfl) (fun _ _ => .fence) fun s _ _ hs => ⟨b, hs.next, cont⟩
theorem Go.init (h : Setup k d) {o o' cnt cnt' : Nat} {a c : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .mbInit a c)) (hm : mm = m) (ha : opd 0 b a = some (adr o)) (hb : opd 0 b c = some cnt) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0)
    (hv : 0 < cnt ∧ cnt ≤ 512) (e : o' = o) (e' : cnt' = cnt) (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .init o' cnt'⟩ :: F) := by
  subst e e'
  have hu : mbCount (cnt' % 2 ^ 32) = some ⟨cnt', by omega⟩ := by rw [Nat.mod_eq_of_lt (by omega), mbCount, dite_eq_left (by omega)]
  refine .does h (R := fun _ _ => ⟨[[.acc ⟨mb t.1 o', .fresh ⟨cnt', by omega⟩⟩]], []⟩) (f := fun _ _ s => s.adv) hp hc hm rfl (fun s hs _ _ => ?_) (fun _ _ => .init _ rfl) fun s _ _ hs => ⟨b, hs.next, cont⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, eightOwn h t (.inl rfl) rfl ho, hu, Option.bind_eq_bind, Option.bind_some]; rfl
theorem Go.wait (h : Setup k d) {o o' x v : Nat} {a p u : Src Reg} {od : Bool} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .waitLoop .acquire .cta x a .parity p [] x false (some u))) (hm : mm = m)
    (ha : opd 0 b a = some (adr o)) (hb : opd 0 b p = some v) (hu : (opd 0 b u).isSome) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o) (hv : Phase.odd .parity v = od) (cont : Go k d t n (pc + 1) m ((x, 1) :: b) F) :
    Go k d t (n + 1) pc m b (⟨ph, q, mm, .wait o' od⟩ :: F) := by
  subst e hv
  obtain ⟨u', hu⟩ := Option.isSome_iff_exists.1 hu
  have he := eightOwn h t (.inl rfl) rfl ho
  refine .does h (R := fun told _ => ⟨[[.acc ⟨mb t.1 o', .read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity v))) (told.own 0)⟩], [.acc ⟨mb t.1 o', .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity v))) (told.own 1)⟩]], []⟩)
    (f := fun _ _ s => (s.set x 1).adv) hp hc hm rfl (fun s hs told pick => ?_) (fun _ _ => .wait) fun s _ _ hs => ⟨_, (hs.set _ _).next, cont⟩
  have h1 := hs.kn.opd (h.text t) ha
  have h2 := hs.kn.opd (h.text t) hb
  have h3 := hs.kn.opd (h.text t) hu
  have e2 : (Exits (env k d t) x false (s.set x 1) && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true := by simp [Exits, Guard.eval, TState.val, TState.set]
  change ((s.val (env k d t) a).bind fun A => ((env k d t).mbar (.sp .shared) A).bind fun l => ((s.val (env k d t) u).map some).bind fun _ => (some (s.set x 1)).bind fun s1 =>
    (guard ((Exits (env k d t) x false s1 && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true) : Option Unit).bind fun _ => (s.val (env k d t) p).bind fun B =>
      some ((⟨[[.acc ⟨l, .read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity B))) (told.own 0)⟩], [.acc ⟨l, .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity B))) (told.own 1)⟩]], []⟩ : Rec), s1.adv)) = _
  rw [h1, Option.bind_some, he, Option.bind_some, h3, Option.map_some, Option.bind_some, Option.bind_some, e2, h2]; rfl
theorem Go.arrive (h : Setup k d) {o o' x c0 n0 tx tx' : Nat} {w : Win} {a c e : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .arrive (.strong (.relaxed, .release) .cta) w x a c e)) (hm : mm = m) (hw : w = .sp .shared ∨ w = .cluster)
    (ha : opd 0 b a = some (adr o)) (h1 : opd 0 b c = some c0) (hb : opd 0 b e = some tx) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (hc0 : 0 < c0 ∧ c0 ≤ 512) (e2 : o' = o) (e1 : n0 = c0) (e3 : tx' = tx) (ht : tx < 2 ^ 32) (cont : ∀ v, Go k d t n (pc + 1) m ((x, v) :: b) F) :
    Go k d t (n + 1) pc m b (⟨ph, q, mm, .arrive o' n0 tx'⟩ :: F) := by
  subst e2 e3 e1
  have hu : mbCount (n0 % 2 ^ 32) = some ⟨n0, by omega⟩ := by rw [Nat.mod_eq_of_lt (by omega), mbCount, dite_eq_left (by omega)]
  refine .does h (R := fun told _ => ⟨[[.acc ⟨mb t.1 o', .rmw (.strong (.relaxed, .release) .cta) (.mb n0 (tx' : Nat)) (some .ret) (told.own 0)⟩]], []⟩)
    (f := fun told pick s => (s.set x (Phase.state (told.own 0) (pick.num 0))).adv) hp hc hm rfl (fun s hs told pick => ?_) (fun _ _ => .arrive) fun s _ _ hs => ⟨_, (hs.set _ _).next, cont _⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) h1, hs.kn.opd (h.text t) hb, eightOwn h t hw rfl ho, hu, Option.bind_eq_bind, Option.bind_some, Nat.mod_eq_of_lt ht]; rfl
theorem Go.commit (h : Setup k d) {o o' : Nat} {a : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .commit a none)) (hm : mm = m) (ha : opd 0 b a = some (adr o)) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o)
    (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .commit o'⟩ :: F) := by
  subst e
  refine .does h (R := fun told _ => ⟨[[.issue .commit]], [[.signal (mb t.1 o') (.mb 1 0) (told.unit 0 0)]]⟩) (f := fun _ _ s => s.adv) hp hc hm rfl (fun s hs told pick => ?_) (fun _ _ => .commit) fun s _ _ hs => ⟨b, hs.next, cont⟩
  simp [Instr.step, hs.kn.opd (h.text t) ha, eightOwn h t (.inr rfl) rfl ho]
theorem Go.ld (h : Setup k d) {o x : Nat} {f : Nat → Nat} {a : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .ld .weak (.sp .shared) 4 [x] a)) (hm : mm = m) (ha : opd 0 b a = some (adr o)) (ho : o + 4 ≤ smBytes ∧ o % 4 = 0) (e : f (ln t) = o)
    (cont : ∀ v, Go k d t n (pc + 1) m ((x, v) :: b) F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .ld f⟩ :: F) := by
  subst e
  refine .does h (R := fun told _ => ⟨[[.acc ⟨by_ t.1 (f (ln t)) 4, .read .weak .ret (told.own 0)⟩]], []⟩) (f := fun told pick s => (s.set x ((told.own 0).loaded 4 (pick.num 0))).adv) hp hc hm rfl (fun s hs told pick => ?_) (fun _ _ => .ld) fun s told pick hs => ⟨_, (hs.set _ _).next, cont _⟩
  simp only [Instr.step, loadStep, hs.kn.opd (h.text t) ha, List.length_singleton, Env.elems_one, fourOwn h t ho, Option.bind_eq_bind, Option.bind_some, Option.map_some]; rfl
theorem Go.stv (h : Setup k d) {o : Nat} {f : Nat → Nat} {a : Src Reg} {xs : List (Src Reg)} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .st .weak (.sp .shared) 4 a xs)) (hm : mm = m) (hl : xs.length = 4) (ha : opd 0 b a = some (adr o)) (hx : (vals 0 b xs).isSome)
    (ho : o + 16 ≤ smBytes ∧ o % 16 = 0) (e : f (ln t) = o) (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .stv f⟩ :: F) := by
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
  refine .does h (R := fun told _ => ⟨[((List.range 4).zip (vs.map (· % 2 ^ (8 * 4)))).map fun (i, v) => .acc ⟨by_ t.1 (f (ln t) + 4 * i) 4, .write .weak v⟩], []⟩) (f := fun _ _ s => s.adv) hp hc hm rfl (fun s hs told pick => ?_) (fun _ _ => .stv (by simpa using hn)) fun s _ _ hs => ⟨b, hs.next, cont⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opds (h.text t) hv, hl, elems_own h t (w := 4) (c := 4) ho (by decide) (by decide), Option.bind_eq_bind, Option.bind_some]
  simp [List.zip_map_left, List.zip_map_right, Function.comp_def]
/-- A score. -/
theorem Go.put (h : Setup k d) {v x' : Nat} {a x : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .st .weak (.sp .global) 2 a [x])) (hm : mm = m) (ha : opd 0 b a = some v) (hx : (opd 0 b x).isSome) (e : x' = v)
    (hv : Arr.out.addr k ≤ v ∧ v + 2 ≤ Arr.out.addr k + Arr.out.size k ∧ v % 2 = 0) (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .put x'⟩ :: F) := by
  subst e
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx
  have hb := h.host.buffers .out
  have hg := h.glBytes t hb hv.1 hv.2.1 (by decide) hv.2.2
  obtain ⟨-, hl, hj⟩ := h.gl_get hb hv.1 hv.2.1
  refine .does h (R := fun told _ => ⟨[[.acc ⟨gl k x' 2, .write .weak (u % 2 ^ (8 * 2))⟩]], []⟩) (f := fun _ _ s => s.adv) hp hc hm rfl (fun s hs told pick => ?_) (fun _ _ => .put ⟨hl, fun j l h => ((hj j l).1 h).2⟩) fun s _ _ hs => ⟨b, hs.next, cont⟩
  simp [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hu, Env.elems_one, hg]
/-- The address of Tensor Memory: 0, or the thread goes to its trap. -/
theorem Go.ptr (h : Setup k d) {x : Nat} {a : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .ld .weak (.sp .shared) 4 [x] a)) (hm : mm = m) (ha : opd 0 b a = some (adr ptrAt))
    (dead : ∀ v, v % 2 ^ 32 ≠ 0 → Flow.Go (env k d t) (fun _ _ => True) (script k d t) Rest n (pc + 1) m ((x, v) :: b) none)
    (cont : ∀ v, v % 2 ^ 32 = 0 → Go k d t n (pc + 1) m ((x, v) :: b) F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .ptr⟩ :: F) := by
  subst hm
  have he := fourOwn h t (o := ptrAt) (by decide)
  have key : ∀ s, At s pc mm b → ∀ told pick, Instr.step (env k d t) s told pick (.ld .weak (.sp .shared) 4 [x] a) = some (⟨[[.acc ⟨by_ t.1 ptrAt 4, .read .weak .ret (told.own 0)⟩]], []⟩, (s.set x ((told.own 0).loaded 4 (pick.num 0))).adv) := fun s hs told pick => by
    simp only [Instr.step, loadStep, hs.kn.opd (h.text t) ha, List.length_singleton, Env.elems_one, he, Option.bind_eq_bind, Option.bind_some, Option.map_some]; rfl
  refine .step (h.text t) hp hc (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨told, pick, hr⟩ _ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
  have hz := (hs.set x ((told.own 0).loaded 4 (pick.num 0))).next
  rw [show ((s.set x ((told.own 0).loaded 4 (pick.num 0))).adv).meets = mm from hs.mt]
  have ho : Right t.1 (wp t) mm .ptr ⟨[[.acc ⟨by_ t.1 ptrAt 4, .read .weak .ret (told.own 0)⟩]], []⟩ := fun st hst o ins hm => by
    obtain rfl := List.mem_singleton.1 hst; cases List.mem_singleton.1 hm
  by_cases hv : (told.own 0).loaded 4 (pick.num 0) % 2 ^ 32 = 0
  · exact .inl ⟨some ⟨ph, q, mm, .ptr⟩, some F, _, _, _, ⟨F, rfl, rfl, .ptr, ho, rfl, .inl rfl⟩, hz, cont _ hv⟩
  · refine .inl ⟨some ⟨ph, q, mm, .ptr⟩, none, _, _, _, ⟨F, rfl, rfl, .ptr, ho, rfl, .inr ⟨rfl, fun hz => hv ?_, rfl⟩⟩, hz, dead _ hv⟩
    obtain ⟨y, hy, h0⟩ := hz _ (.head _) _ _ (.head _)
    rw [hy, Val.loaded]; omega
end Lachesis.SparseScores.Pf.Trip
