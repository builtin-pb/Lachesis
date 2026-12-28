import Kernels.GemmListener.Sim

/-! # One rule for each kind of line: lines that are no meeting

An entry's rule asks for the line (`hc`, by `rfl`), that the entry is of this line and has the right number of meetings (`hi`, `hm`, by `rfl` or `omega`), that the thread is the elected lane if the entry is only its (`hl`), and for the operands' numbers.
-/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n pc m cl : Nat} {q : St} {b : Regs} {F : List Entry} {v j i mm : Nat} {le : Bool}

/-! ## Two forms of rule, and what loads and stores do -/

section
variable {pc' : Nat} {b' : Regs} {g : Guard Reg} {i' : Instr Reg}

/-- A line that makes no record. -/
theorem Go.still (h : Setup k d) (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (g, i')) (Z : State → State)
    (key : ∀ s, At s pc m cl q b → ∀ told pick, Instr.step (env k d t) s told pick i' = some (⟨[], []⟩, Z s)) (hz : ∀ s, At s pc m cl q b → At (Z s) pc' m cl q b')
    (cont : Go k d t a n pc' m cl q b' F) (hg : ∀ s, At s pc m cl q b → g.eval (env k d t) s = some true := by exact fun _ _ => rfl) : Go k d t a (n + 1) pc m cl q b F :=
  .silent (pc' := pc') h hp hc hg (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hr⟩ => by
    cases (key s hs _ _).symm.trans hr; exact ⟨rfl, b', hz s hs, cont⟩

/-- A line that makes the next entry's record, and neither meets others nor reads an answer. -/
theorem Go.one (h : Setup k d) {x : Act} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (g, i')) (hi : i = pc) (hm : mm = m) (hl : le = true → q.fl = true) (hx : x.isMeet = false ∧ ∀ s v, x ≠ .answer s v)
    (R : Told → Pick → Rec) (Z : State → Told → Pick → State) (key : ∀ s, At s pc m cl q b → ∀ told pick, Instr.step (env k d t) s told pick i' = some (R told pick, Z s told pick))
    (did : ∀ s, At s pc m cl q b → ∀ told pick m0, ∃ q' b', q'.slip = q.slip ∧ Did k d t.1 (wp t) (ln t) pc m0 x q (R told pick) m0 q' ∧ At (Z s told pick) (pc + 1) m cl q' b' ∧ Go k d t a n (pc + 1) m cl q' b' F)
    (hg : ∀ s, At s pc m cl q b → g.eval (env k d t) s = some true := by exact fun _ _ => rfl) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, x, le⟩ :: F) := fun s hs => by
  subst hi hm
  have hf := hs.fetch (t := t) h hp hc
  have can := Can.valid hf (hg s hs) ⟨.all, .all, _, _, key s hs _ _⟩
  refine .inr (.inr ⟨.inl can, fun r z hn => .inl ?_⟩)
  obtain ⟨told, pick, hr⟩ := took hf (hg s hs) (next_valid can hn)
  cases (key s hs _ _).symm.trans hr
  obtain ⟨q', b', e, hd, hz, cont⟩ := did s hs told pick s.meets
  have hm : (Z s told pick).meets = s.meets := by have h1 := hs.mt; have h2 := hz.mt; omega
  refine ⟨_, q', F, by rw [hm]; exact .did hs.mt hl hd (fun _ e => nomatch hx.1.symm.trans e) (fun s v e => (hx.2 s v e).elim) (fun _ _ e => nomatch hx.1.symm.trans (congrArg Act.isMeet e)), cont _ hz⟩
end

section
variable {e : Env Reg Loc} {s : State} {told : Told} {pick : Pick} {sp : Win} {w : Nat} {ds : List Reg} {y : Src Reg} {u : Nat}

theorem ld_step {f : Nat → Fp} (ha : s.val e y = some u) (he : e.elems sp w ds.length u = some ((List.range ds.length).map f)) : Instr.step e s told pick (.ld .weak sp w ds y) =
    some (⟨[(List.range ds.length).map fun j => .acc ⟨f j, .read .weak .ret (told.own j)⟩], []⟩, (ds.zipIdx.foldl (fun t p => t.set p.1 ((told.own p.2).loaded w (pick.num p.2))) s).adv) := by
  have hz : ((List.range ds.length).map f).zipIdx.map (fun (l, j) => (.acc ⟨l, .read .weak .ret (told.own j)⟩ : Ev Loc)) = (List.range ds.length).map fun j => .acc ⟨f j, .read .weak .ret (told.own j)⟩ :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  simp only [Instr.step, loadStep, ha, he, Option.bind_eq_bind, Option.bind_some, hz]; rfl

theorem st_step {ls : List Fp} {xs : List (Src Reg)} {ns : List Nat} (ha : s.val e y = some u) (he : e.elems sp w xs.length u = some ls) (hx : xs.mapM (s.val e) = some ns) : Instr.step e s told pick (.st .weak sp w y xs) =
    some (⟨[(ls.zip ns).map fun (l, x) => .acc ⟨l, .write .weak (x % 2 ^ (8 * w))⟩], []⟩, s.adv) := by
  simp only [Instr.step, ha, he, hx, Option.bind_eq_bind, Option.bind_some]; rfl

/-- Bytes at one place, cut into elements. -/
theorem elems_of {c : Nat} {f : Nat → Loc} (hb : e.bytes sp (w * c) (w * c) u = some ((List.range (w * c)).map f)) : e.elems sp w c u = some ((List.range c).map fun i => (List.range w).map fun j => f (i * w + j)) := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, hg, hb⟩ := hb
  have hj := (Front.mapM_getElem? hb).2
  simp only [Env.elems, hg, Option.bind_eq_bind, Option.bind_some]
  refine mapM_all fun i hi => mapM_all fun j hj' => ?_
  rw [List.mem_range] at hi hj'
  have : i * w + j < w * c := by have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hi); rw [Nat.mul_succ, Nat.mul_comm] at this; omega
  simpa [this, Nat.add_assoc] using hj (i * w + j)
end

theorem Setup.elemsOwn (h : Setup k d) (t : Thread k) {w c o : Nat} (hn : o + w * c ≤ smBytes) (h0 : 0 < w * c) (ha : o % (w * c) = 0) (hal : 1024 % (w * c) = 0) :
    (env k d t).elems (.sp .shared) w c (adr (rk k t.1) o) = some ((List.range c).map fun i => by_ t.1 (o + w * i) w) := by
  rw [elems_of (h.bytesOwn t hn h0 ha hal)]
  simp only [by_, Nat.add_assoc, Nat.mul_comm w]

theorem Setup.mbOwn (h : Setup k d) (t : Thread k) {o : Nat} (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) : (env k d t).mbar (.sp .shared) (adr (rk k t.1) o) = some (mb t.1 o) := by
  rw [mb, by_]; exact h.bytesOwn t ho.1 (by decide) ho.2 (by decide)

/-- A state in which registers have been set one after another. -/
theorem At.sets (f : Nat → Nat) : ∀ (l : List (Reg × Nat)) {s : State} {b : Regs}, At s pc m cl q b → At (l.foldl (fun t p => t.set p.1 (f p.2)) s) pc m cl q ((l.map fun p => (p.1, f p.2)).reverse ++ b)
  | [], _, _, hs => hs
  | p :: l, _, _, hs => by simpa using At.sets f l (hs.set p.1 (f p.2))

/-- After a line whose numbers change what a thread goes by. -/
theorem At.told {s : State} {q' : St} (hs : At s pc m cl q b) (e : q'.slip = q.slip) : At s pc m cl q' b := ⟨hs.pc, by rw [e]; exact hs.mt, hs.kn, hs.clu⟩

/-! ## Lines that make no record -/

theorem Go.policy (h : Setup k d) {x : Src Reg} {u : Nat} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .policy x)) (ha : opd (win t) b x = some u) (hv : u % 2 ^ 64 ∈ cachePolicies)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b F :=
  .still h hp hc _ (fun s hs told pick => by simp only [Instr.step, hs.opd h ha, show (env k d t).policy (u % 2 ^ 64) = true from by change (cachePolicies.contains _ || _) = _; rw [List.contains_iff_mem.2 hv, Bool.true_or], Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte]; rfl) (fun _ hs => hs.next) cont

/-- `prefetch.tensormap` of one of the six maps. -/
theorem Go.prefetch (h : Setup k d) {x : Src Reg} {u o : Nat} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .prefetchMap x)) (ha : opd (win t) b x = some u) (hv : u = place o) (ho : o ∈ [128, 384, 640, 896, 1408, 1664])
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b F := by
  subst hv
  have hm : ((env k d t).tmap (place o)).isSome = true := by
    change (k.maps.lookup _).isSome = true
    rw [h.host.maps]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact .still h hp hc _ (fun s hs told pick => by simp only [Instr.step, hs.opd h ha, Option.bind_eq_bind, Option.bind_some, guard, hm, true_or, ↓reduceIte]; rfl) (fun _ hs => hs.next) cont

/-- `mapa` to the block of rank `r'`. -/
theorem Go.mapa (h : Setup k d) {x o r r' : Nat} {y z : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .mapa x y z)) (ha : opd (win t) b y = some (adr r o)) (hb : opd (win t) b z = some r') (hr : r < 4) (ho : o < smBytes) (hr' : r' < 4)
    (cont : Go k d t a n (pc + 1) m cl q ((x, adr r' o) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .still h hp hc (fun s => (s.set x (adr r' o)).adv) (fun s hs told pick => by
      change ((s.val (env k d t) y).bind fun A => (s.val (env k d t) z).bind fun B => ((env k d t).mapa A B).bind fun v => some ((⟨[], []⟩ : Rec), (s.set x v).adv)) = _
      rw [hs.opd h ha, Option.bind_some, hs.opd h hb, Option.bind_some, h.mapaAdr t hr ho hr', Option.bind_some]) (fun _ hs => (hs.set _ _).next) cont
theorem Go.mapaYes (h : Setup k d) {x o r r' g w : Nat} {y z : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (some (g, true), .mapa x y z)) (hg : b.lookup g = some w) (hw : w ≠ 0) (ha : opd (win t) b y = some (adr r o)) (hb : opd (win t) b z = some r') (hr : r < 4) (ho : o < smBytes) (hr' : r' < 4)
    (cont : Go k d t a n (pc + 1) m cl q ((x, adr r' o) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .still h hp hc (fun s => (s.set x (adr r' o)).adv) (fun s hs told pick => by
      change ((s.val (env k d t) y).bind fun A => (s.val (env k d t) z).bind fun B => ((env k d t).mapa A B).bind fun v => some ((⟨[], []⟩ : Rec), (s.set x v).adv)) = _
      rw [hs.opd h ha, Option.bind_some, hs.opd h hb, Option.bind_some, h.mapaAdr t hr ho hr', Option.bind_some]) (fun _ hs => (hs.set _ _).next) cont fun s hs => by rw [hs.guard hg]; simp [hw]

/-- The query whether an answer says yes; and, where it does, for a field of its square. -/
theorem Go.isYes (h : Setup k d) {x u : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .clcQuery x y 64 none)) (ha : opd (win t) b y = some u)
    (cont : Go k d t a n (pc + 1) m cl q ((x, (more u).toNat) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .still h hp hc _ (fun s hs told pick => by simp only [Instr.step, hs.opd h ha, Option.bind_eq_bind, Option.bind_some]; rfl) (fun _ hs => (hs.set _ _).next) cont

/-- Fields of the parameter that lie one after another. -/
theorem Go.params (h : Setup k d) {ds : List Reg} {w o u : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .param) w ds y)) (ha : opd (win t) b y = some u) (hv : u = 262144 + o)
    (hw : 0 < w * ds.length ∧ 128 % (w * ds.length) = 0 ∧ o % (w * ds.length) = 0 ∧ o + w * ds.length ≤ 2048)
    (cont : Go k d t a n (pc + 1) m cl q ((ds.zipIdx.map fun p => (p.1, field k (o + w * p.2) w)).reverse ++ b) F) : Go k d t a (n + 1) pc m cl q b F := by
  subst hv
  have h0 : 0 < w := Nat.pos_of_mul_pos_right hw.1
  have he := elems_of (h.parBytes t hw.1 hw.2.1 hw.2.2.1 hw.2.2.2)
  refine .step h hp hc (fun s hs => ⟨.all, .all, _, _, ld_step (hs.opd h ha) he⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  cases (ld_step (hs.opd h ha) he).symm.trans hr
  generalize hst : ((List.range ds.length).map fun i => (.acc ⟨(List.range w).map fun j => .byte par.name none (o + (i * w + j)), .read .weak .ret (told.own i)⟩ : Ev Loc)) = st
  have hq : Quiet k d ⟨[st], []⟩ := by
    subst hst
    refine ⟨rfl, .inr ⟨_, rfl, fun x hx => ?_⟩⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    refine ⟨fun e => ?_, .inl fun l hl => ?_⟩
    · have := congrArg List.length e; simp at this; omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl; exact ⟨_, rfl⟩
  by_cases ho : Heard k d ⟨[st], []⟩
  · refine .inl ⟨none, q, pc + 1, m, cl, _, F, ?_, (At.sets (fun j => (told.own j).loaded w (pick.num j)) ds.zipIdx hs).next, ?_⟩
    · have : (ds.zipIdx.foldl (fun t p => t.set p.1 ((told.own p.2).loaded w (pick.num p.2))) s).meets = s.meets := by
        have h1 := hs.mt; have h2 := (At.sets (fun j => (told.own j).loaded w (pick.num j)) ds.zipIdx hs).mt; omega
      change Step k d t a s.meets q F _ none (ds.zipIdx.foldl _ s).meets q F
      rw [this]; exact .quiet hq ho
    · convert cont using 3
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨x, i⟩ := p
      have hi : i < ds.length := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)).1
      obtain ⟨y', e, hy⟩ := ho _ (.head _) ((List.range w).map fun j => .byte par.name none (o + (i * w + j))) (told.own i)
        (hst ▸ List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) (fun l hl => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl; exact ⟨_, rfl⟩) (k.arg 0 / 256 ^ (o + w * i)) fun j l hl => by
          simp only [List.getElem?_map, Option.map_eq_some_iff] at hl
          obtain ⟨j', hj', rfl⟩ := hl
          obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hj'
          rw [h.parInit, Nat.div_div_eq_div_mul, ← pow_add, List.getElem_range, Nat.mul_comm w, Nat.add_assoc]
      simp only [List.length_map, List.length_range] at hy
      change (x, (told.own i).loaded w (pick.num i)) = (x, k.arg 0 / 256 ^ (o + w * i) % 256 ^ w)
      rw [e, Val.loaded, ← hy, pow_mul]; rfl
  · exact .inr (.param hq ho)

/-- A field of the parameter, whole, of 1, 4 or 8 bytes, or four at once. -/
theorem Go.param (h : Setup k d) {x w o u : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .param) w [x] y)) (ha : opd (win t) b y = some u) (hv : u = 262144 + o) (hw : w ∈ [1, 4, 8]) (ho : o % w = 0) (he : o + w ≤ 2048)
    (cont : Go k d t a n (pc + 1) m cl q ((x, field k o w) :: b) F) : Go k d t a (n + 1) pc m cl q b F := by
  have : 0 < w ∧ 128 % w = 0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> decide
  exact .params h hp hc ha hv (by simpa using ⟨this.1, this.2, ho, he⟩) cont
theorem Go.param2 (h : Setup k d) {x x' o u : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .param) 4 [x, x'] y)) (ha : opd (win t) b y = some u) (hv : u = 262144 + o) (ho : o % 8 = 0) (he : o + 8 ≤ 2048)
    (cont : Go k d t a n (pc + 1) m cl q ((x', field k (o + 4) 4) :: (x, field k o 4) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .params h hp hc ha hv ⟨Nat.succ_pos _, by simp, ho, he⟩ cont
theorem Go.param4 (h : Setup k d) {x0 x1 x2 x3 o u : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .param) 4 [x0, x1, x2, x3] y)) (ha : opd (win t) b y = some u) (hv : u = 262144 + o) (ho : o % 16 = 0) (he : o + 16 ≤ 2048)
    (cont : Go k d t a n (pc + 1) m cl q ((x3, field k (o + 12) 4) :: (x2, field k (o + 8) 4) :: (x1, field k (o + 4) 4) :: (x0, field k o 4) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .params h hp hc ha hv ⟨Nat.succ_pos _, by simp, ho, he⟩ cont

/-- The end. -/
theorem Go.exit (h : Setup k d) (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .exit)) : Go k d t a (n + 2) pc m cl q b [] := by
  refine .step h hp hc (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z hs ⟨_, _, hr⟩ => ?_
  cases hr
  refine .inl ⟨none, q, (env k d t).code.length, m, cl, b, [], .quiet ⟨rfl, .inr ⟨_, rfl, by simp [QuietEv]⟩⟩ fun _ h => ?_, ⟨rfl, hs.mt, hs.kn, hs.clu⟩, fun s' hs' => .inl ⟨rfl, by simp [Exited, hs'.pc]⟩⟩
  obtain rfl := List.mem_singleton.1 h
  intro _ _ h; cases List.mem_singleton.1 h

/-! ## Scales -/

/-- The bytes of the scale at `u` are the host's: it is one of a row's or a column's. -/
def ScaleAt (k : KLaunch) (u : Nat) : Prop := (∃ i < tokenScales k, u = Arr.tokenScale.addr k + 4 * i) ∨ ∃ i < weightScales k, u = Arr.weightScale.addr k + 4 * i

/-- The host wrote the scales. -/
theorem ScaleAt.bytes (h : Setup k d) (t : Thread k) {u : Nat} (hu : ScaleAt k u) : (env k d t).bytes (.sp .global) 4 4 u = some (gl k u 4) ∧ gl k u 4 ≠ [] ∧ ∀ l ∈ gl k u 4, Given k d l := by
  obtain ⟨A, hA, i, hi, rfl⟩ : ∃ A : Arr, (A = .tokenScale ∨ A = .weightScale) ∧ ∃ i, 4 * i + 4 ≤ A.size k ∧ u = A.addr k + 4 * i := by
    rcases hu with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · exact ⟨_, .inl rfl, i, by change _ ≤ 4 * tokenScales k; omega, e⟩
    · exact ⟨_, .inr rfl, i, by change _ ≤ 4 * weightScales k; omega, e⟩
  have hne : A ≠ .out := by rcases hA with rfl | rfl <;> decide
  have h4 := h.host.aligned.2 A (by rcases hA with rfl | rfl <;> simp)
  have hw := h.host.written A hne
  have hb := KLaunch.Written.buffer hw
  obtain ⟨-, hlen, -⟩ := h.gl_get hb (a := A.addr k + 4 * i) (w := 4) (by omega) (by omega)
  refine ⟨h.glBytes t hb (by omega) (by omega) (by decide) (by omega), fun e => (by rw [e] at hlen; cases hlen), fun l hl => ?_⟩
  obtain ⟨j, hj, hl⟩ := mem_gl hl
  obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte hl
  obtain ⟨x, hx⟩ := KLaunch.Written.holds hw (q := A.addr k + 4 * i) (k := 4) (by omega) (by omega)
  refine ⟨⟨_, _, rfl⟩, ⟨_, KLaunch.Holds.init h.admits hx hj hl⟩, fun j' hj' e => ?_⟩
  have e := KLaunch.allocLoc_inj hl e
  rcases h.host.apart A hne with h | h <;> omega

/-- A load of a scale, or in a senseless square of anything. -/
theorem Go.glob (h : Setup k d) {x u : Nat} {y : Src Reg} {G : Entry} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .global) 4 [x] y)) (ha : opd (win t) b y = some u) (hu : ScaleAt k u ∨ 0 < G.v ∧ ¬Real k a (G.v - 1)) (hg : G.act.glob = true)
    (did : ∀ m0 r e, (∃ w, r = ⟨[[.acc ⟨gl k u 4, .read .weak .ret w⟩]], []⟩ ∧ (gl k u 4 ≠ [] ∧ ∀ l ∈ gl k u 4, Given k d l) ∧ Loaded 4 w e) ∨ (0 < G.v ∧ ¬Real k a (G.v - 1)) ∧ Astray r → m = m0 + q.slip →
      ∃ tg q' F', Step k d t a m0 q (G :: F) r tg m0 q' F' ∧ q'.slip = q.slip ∧ Go k d t a n (pc + 1) m cl q' ((x, e) :: b) F') : Go k d t a (n + 1) pc m cl q b (G :: F) := by
  have key {s : State} (hs : At s pc m cl q b) {fp} (hb : (env k d t).bytes (.sp .global) 4 4 u = some fp) (told pick) := ld_step (told := told) (pick := pick) (ds := [x]) (f := fun _ => fp) (hs.opd h ha) (by rw [List.length_singleton, Env.elems_one, hb]; rfl)
  rcases hu with hu | hu
  · obtain ⟨hb, hf⟩ := hu.bytes h t
    refine .step h hp hc (fun s hs => ⟨.all, .all, _, _, key hs hb _ _⟩) fun s r z hs ⟨told, pick, hr⟩ => .inl ?_
    cases (key hs hb _ _).symm.trans hr
    obtain ⟨tg, q', F', hst, e2, cont⟩ := did s.meets _ _ (.inl ⟨_, rfl, hf, Val.loads _ _ (pick.num 0)⟩) hs.mt
    exact ⟨tg, q', _, _, _, _, F', hst, (hs.set x _).next.told e2, cont⟩
  · refine .frail h hp hc (.inr ⟨hg, hu⟩) (by simpa [Instr.srcs] using ⟨u, ha⟩) rfl (fun s r z hs ⟨told, pick, hr⟩ => .inl ?_) fun s hs vs => ?_
    · cases hb : (env k d t).bytes (.sp .global) 4 4 u with
      | none => simp [Instr.step, loadStep, hs.opd h ha, Env.elems_one, hb] at hr
      | some fp =>
        cases (key hs hb _ _).symm.trans hr
        simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
        obtain ⟨_, -, hb⟩ := hb
        have hf : fp ≠ [] ∧ ∀ l ∈ fp, ∃ i o, l = .heap i o := by
          refine ⟨fun e => (by rw [e] at hb; exact nomatch (Front.mapM_getElem? hb).1), fun l hl => ?_⟩
          obtain ⟨_, -, hl⟩ := mapM_mem hb _ hl
          rw [h.global] at hl
          obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte hl
          exact ⟨_, _, rfl⟩
        obtain ⟨tg, q', F', hst, e2, cont⟩ := did s.meets _ _ (.inr ⟨hu, .inr ⟨fp, _, rfl, hf⟩⟩) hs.mt
        exact ⟨tg, q', _, _, _, _, F', hst, (hs.set x _).next.told e2, cont⟩
    · obtain ⟨tg, q', F', hst, e2, cont⟩ := did s.meets _ (vs x) (.inr ⟨hu, .inl rfl⟩) hs.mt
      exact ⟨tg, q', m, F', hst, by rw [e2]; exact hs.mt, cont⟩

/-- A load of a scale that is no entry: later ones of the same place go over it. In a senseless square it may lie anywhere, or nowhere. -/
theorem Go.scale (h : Setup k d) {x u : Nat} {y : Src Reg} {G : Entry} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .global) 4 [x] y)) (ha : opd (win t) b y = some u) (hu : ScaleAt k u ∨ 0 < G.v ∧ ¬Real k a (G.v - 1))
    (cont : ∀ e, Go k d t a n (pc + 1) m cl q ((x, e) :: b) (G :: F)) (hg : G.act.glob = true := by rfl) : Go k d t a (n + 1) pc m cl q b (G :: F) := by
  refine .glob h hp hc ha hu hg fun m0 r e hr _ => ⟨none, q, _, ?_, rfl, cont e⟩
  rcases hr with ⟨w, rfl, hf, -⟩ | ⟨hv, hr⟩
  · refine .quiet ⟨rfl, .inr ⟨_, rfl, fun x hx => ?_⟩⟩ fun st hs fp' u' hx hl => ?_
    · obtain rfl := List.mem_singleton.1 hx; exact ⟨hf.1, .inr hf.2⟩
    · obtain rfl := List.mem_singleton.1 hs
      cases List.mem_singleton.1 hx
      obtain ⟨l, hm⟩ := List.exists_mem_of_ne_nil _ hf.1
      obtain ⟨⟨_, _, rfl⟩, -⟩ := hf.2 l hm
      obtain ⟨_, e⟩ := hl _ hm; cases e
  · exact .dull hg hv hr

/-- The loads whose numbers count. -/
theorem Go.row (h : Setup k d) {x u r : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .global) 4 [x] y)) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b y = some u) (hu : (r < tokenScales k ∧ u = Arr.tokenScale.addr k + 4 * r) ∨ 0 < v ∧ ¬Real k a (v - 1))
    (cont : ∀ e, Go k d t a n (pc + 1) m cl { q with row := e } ((x, e) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .row r, false⟩ :: F) := by
  subst hi hm
  refine .glob h hp hc ha (hu.imp_left fun h => .inl ⟨r, h⟩) rfl fun m0 _ e hr hm => ⟨some ⟨v, j, i, mm, .row r, false⟩, { q with row := e }, F, ?_, rfl, cont e⟩
  rcases hr with ⟨w, rfl, hf, hl⟩ | ⟨hv, hr⟩
  · rcases hu with ⟨-, rfl⟩ | hv
    · exact .did hm nofun (.row hf rfl fun x hx => by subst hx; exact hl) nofun nofun nofun
    · exact .blind hv (.inr ⟨_, _, rfl, hf.1, fun l hl => (hf.2 l hl).1⟩) nofun (.inl ⟨⟨_, rfl⟩, rfl⟩)
  · exact .blind hv hr nofun (.inl ⟨⟨_, rfl⟩, rfl⟩)
theorem Go.colOne (h : Setup k d) {x u r : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .global) 4 [x] y)) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b y = some u) (hu : (r < weightScales k ∧ u = Arr.weightScale.addr k + 4 * r) ∨ 0 < v ∧ ¬Real k a (v - 1))
    (cont : ∀ e, Go k d t a n (pc + 1) m cl { q with scale := e, col := fun _ => e } ((x, e) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .colOne r, false⟩ :: F) := by
  subst hi hm
  refine .glob h hp hc ha (hu.imp_left fun h => .inr ⟨r, h⟩) rfl fun m0 _ e hr hm => ⟨some ⟨v, j, i, mm, .colOne r, false⟩, { q with scale := e, col := fun _ => e }, F, ?_, rfl, cont e⟩
  rcases hr with ⟨w, rfl, hf, hl⟩ | ⟨hv, hr⟩
  · rcases hu with ⟨-, rfl⟩ | hv
    · exact .did hm nofun (.colOne hf rfl fun x hx => by subst hx; exact hl) nofun nofun nofun
    · exact .blind hv (.inr ⟨_, _, rfl, hf.1, fun l hl => (hf.2 l hl).1⟩) nofun (.inr ⟨⟨_, rfl⟩, rfl⟩)
  · exact .blind hv hr nofun (.inr ⟨⟨_, rfl⟩, rfl⟩)
/-- A column's scale staged for the block's other lanes, and four of them loaded. -/
theorem Go.stage (h : Setup k d) {c e : Nat} {own : Bool} {x y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .st .weak (.sp .shared) 4 x [y])) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b x = some (adr (rk k t.1) (scaleAt c))) (hb : opd (win t) b y = some e) (he : own = true → e % 2 ^ 32 = q.scale % 2 ^ 32) (hc' : c < 128)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .stage c own, false⟩ :: F) :=
  .one h hp hc hi hm nofun ⟨rfl, nofun⟩ (fun _ _ => _) (fun s _ _ => _)
    (fun s hs _ _ => st_step (hs.opd h ha) (h.elemsOwn t (w := 4) (c := 1) (by unfold scaleAt smBytes; omega) (by decide) (by unfold scaleAt; omega) (by decide)) (hs.kn.opds (h.text t) (ns := [e]) (by simp only [vals, hb])))
    fun s hs _ _ _ => ⟨q, b, rfl, .stage he, hs.next, cont⟩
theorem Go.cols (h : Setup k d) {c x0 x1 x2 x3 : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .shared) 4 [x0, x1, x2, x3] y)) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b y = some (adr (rk k t.1) (scaleAt (4 * c)))) (hc' : c < 32)
    (cont : ∀ f : Nat → Nat, (∀ j, j / 4 ≠ c % 8 → f j = q.col j) → Go k d t a n (pc + 1) m cl { q with col := f } ((x3, f (4 * (c % 8) + 3)) :: (x2, f (4 * (c % 8) + 2)) :: (x1, f (4 * (c % 8) + 1)) :: (x0, f (4 * (c % 8))) :: b) F) :
    Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .cols c, false⟩ :: F) := by
  have he := h.elemsOwn t (w := 4) (c := 4) (o := scaleAt (4 * c)) (by unfold scaleAt smBytes; omega) (by decide) (by unfold scaleAt; omega) (by decide)
  refine .one h hp hc hi hm nofun ⟨rfl, nofun⟩ _ (fun s told pick => ((((s.set x0 ((told.own 0).loaded 4 (pick.num 0))).set x1 ((told.own 1).loaded 4 (pick.num 1))).set x2 ((told.own 2).loaded 4 (pick.num 2))).set x3 ((told.own 3).loaded 4 (pick.num 3))).adv)
    (fun s hs told pick => ld_step (ds := [x0, x1, x2, x3]) (hs.opd h ha) he) fun s hs told pick m0 => ?_
  let f (j : Nat) : Nat := if j / 4 = c % 8 then (told.own (j % 4)).loaded 4 (pick.num (j % 4)) else q.col j
  have hf (j : Nat) (hj : j < 4) : f (4 * (c % 8) + j) = (told.own j).loaded 4 (pick.num j) := by
    simp only [f, show (4 * (c % 8) + j) / 4 = c % 8 by omega, show (4 * (c % 8) + j) % 4 = j by omega, ↓reduceIte]
  have ho (j : Nat) (hj : j / 4 ≠ c % 8) : f j = q.col j := ite_eq_right hj
  have hs' := ((((hs.set x0 ((told.own 0).loaded 4 (pick.num 0))).set x1 ((told.own 1).loaded 4 (pick.num 1))).set x2 ((told.own 2).loaded 4 (pick.num 2))).set x3 ((told.own 3).loaded 4 (pick.num 3))).next.told (q' := { q with col := f }) rfl
  have := cont f ho
  rw [hf 3 (by decide), hf 2 (by decide), hf 1 (by decide), show f (4 * (c % 8)) = _ from hf 0 (by decide)] at this
  refine ⟨{ q with col := f }, _, rfl, ?_, hs', this⟩
  have e (j : Nat) : scaleAt (4 * c) + 4 * j = scaleAt (4 * c + j) := by unfold scaleAt; omega
  simp only [e]
  exact .cols (vs := (List.range 4).map told.own) rfl rfl ho fun j hj x hx => by
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hx
    change f (4 * (c % 8) + j) = _
    rw [hf j hj, hx]; rfl
/-- Eight results stored, reckoned from the row's scale `r` and the columns' `C`. -/
theorem Go.put (h : Setup k d) {o o' c c' u0 u1 u2 u3 r : Nat} {C : Nat → Nat} {own : Bool} {x y0 y1 y2 y3 : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .st .weak (.sp .shared) 4 x [y0, y1, y2, y3])) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b x = some (adr (rk k t.1) o)) (ho : o % 16 = 0 ∧ o + 16 ≤ smBytes)
    (h0 : opd (win t) b y0 = some u0) (h1 : opd (win t) b y1 = some u1) (h2 : opd (win t) b y2 = some u2) (h3 : opd (win t) b y3 = some u3) (hC : q.col = C) (hr : own = true → r = q.row)
    (e0 : Two (q.sums (8 * c + 0)) (q.sums (8 * c + 1)) r (C (8 * c + 0)) (C (8 * c + 1)) u0) (e1 : Two (q.sums (8 * c + 2)) (q.sums (8 * c + 3)) r (C (8 * c + 2)) (C (8 * c + 3)) u1)
    (e2 : Two (q.sums (8 * c + 4)) (q.sums (8 * c + 5)) r (C (8 * c + 4)) (C (8 * c + 5)) u2) (e3 : Two (q.sums (8 * c + 6)) (q.sums (8 * c + 7)) r (C (8 * c + 6)) (C (8 * c + 7)) u3) (eo : o' = o)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .put o' c' c own, false⟩ :: F) := by
  subst hC eo
  exact .one h hp hc hi hm nofun ⟨rfl, nofun⟩ (fun _ _ => _) (fun s _ _ => _)
    (fun s hs _ _ => st_step (hs.opd h ha) (h.elemsOwn t (w := 4) (c := 4) ho.2 (by decide) ho.1 (by decide)) (hs.kn.opds (h.text t) (ns := [u0, u1, u2, u3]) (by simp only [vals, h0, h1, h2, h3])))
    fun s hs _ _ _ => ⟨q, b, rfl, .put (r := r) (vs := [u0 % 2 ^ 32, u1 % 2 ^ 32, u2 % 2 ^ 32, u3 % 2 ^ 32]) rfl hr fun x hx v hv => by
      obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      all_goals cases hv
      exacts [⟨_, e0, rfl⟩, ⟨_, e1, rfl⟩, ⟨_, e2, rfl⟩, ⟨_, e3, rfl⟩], hs.next, cont⟩

/-! ## Barriers, fences, marks -/

theorem Go.fence (h : Setup k d) {f : Fence} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .fence f)) (hi : i = pc) (hm : mm = m) (hl : le = true → q.fl = true)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .fence f, le⟩ :: F) :=
  .one h hp hc hi hm hl ⟨rfl, nofun⟩ _ (fun s _ _ => s.adv) (fun _ _ _ _ => rfl) fun _ hs _ _ _ => ⟨q, b, rfl, .fence, hs.next, cont⟩
theorem Go.commitG (h : Setup k d) (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .groupCommit true)) (hi : i = pc) (hm : mm = m)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .commitG, false⟩ :: F) :=
  .one h hp hc hi hm nofun ⟨rfl, nofun⟩ _ (fun s _ _ => s.adv) (fun _ _ _ _ => rfl) fun _ hs _ _ _ => ⟨q, b, rfl, .commitG, hs.next, cont⟩
theorem Go.waitRead (h : Setup k d) (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .asyncWait (.groupRead 1))) (hi : i = pc) (hm : mm = m)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .waitRead, false⟩ :: F) :=
  .one h hp hc hi hm nofun ⟨rfl, nofun⟩ _ (fun s _ _ => s.adv) (fun _ _ _ _ => rfl) fun _ hs _ _ _ => ⟨q, b, rfl, .waitRead, hs.next, cont⟩
theorem Go.init (h : Setup k d) {o o' cnt cnt' : Nat} {x y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .mbInit x y)) (hi : i = pc) (hm : mm = m) (hl : le = true → q.fl = true)
    (ha : opd (win t) b x = some (adr (rk k t.1) o)) (hb : opd (win t) b y = some cnt) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (hn : 0 < cnt ∧ cnt < 2 ^ 20) (e : o' = o) (e' : cnt' = cnt)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .init o' cnt', le⟩ :: F) := by
  subst e e'
  obtain ⟨u, hc', hu⟩ : ∃ u, mbCount (cnt' % 2 ^ 32) = some u ∧ u.1 = cnt' := ⟨⟨cnt', hn⟩, by rw [Nat.mod_eq_of_lt (by omega), mbCount, dite_eq_left hn], rfl⟩
  refine .one h hp hc hi hm hl ⟨rfl, nofun⟩ (fun _ _ => ⟨[[.acc ⟨mb t.1 o', .fresh u⟩]], []⟩) (fun s _ _ => s.adv) (fun s hs _ _ => ?_) fun _ hs _ _ _ => ⟨q, b, rfl, .init _ hu, hs.next, cont⟩
  change ((s.val (env k d t) x).bind fun A => ((env k d t).mbar (.sp .shared) A).bind fun l => (s.val (env k d t) y).bind fun B => (mbCount (B % 2 ^ 32)).bind fun c => some ((⟨[[.acc ⟨l, .fresh c⟩]], []⟩ : Rec), s.adv)) = _
  rw [hs.opd h ha, Option.bind_some, h.mbOwn t ho, Option.bind_some, hs.opd h hb, Option.bind_some, hc', Option.bind_some]

/-- A wait: `y` is the parity asked for, 1 where an even number of phases must be complete. -/
theorem Go.wait (h : Setup k d) {o o' x u r : Nat} {y p z : Src Reg} {rd : Rd} {sc : Scope} {od : Bool} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .waitLoop rd sc x y .parity p [] x false (some z))) (hi : i = pc) (hm : mm = m)
    (ha : opd (win t) b y = some (adr r o)) (hr : r = rk k t.1) (hb : opd (win t) b p = some u) (hu : (opd (win t) b z).isSome) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o) (hv : u = if od then 1 else 0)
    (cont : Go k d t a n (pc + 1) m cl q ((x, 1) :: b) F) (hl : le = true → q.fl = true := by exact nofun) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .wait o' od rd sc, le⟩ :: F) := by
  subst e hr
  obtain ⟨u', hu⟩ := Option.isSome_iff_exists.1 hu
  obtain rfl : Phase.odd .parity u = od := by subst hv; cases od <;> rfl
  clear hv
  refine .one h hp hc hi hm hl ⟨rfl, nofun⟩ (fun told _ => ⟨[[.acc ⟨mb t.1 o', .read (.strong .relaxed sc) (.test (.parity (Phase.odd .parity u))) (told.own 0)⟩], [.acc ⟨mb t.1 o', .read (.strong rd sc) (.wait (.parity (Phase.odd .parity u))) (told.own 1)⟩]], []⟩)
    (fun s _ _ => (s.set x 1).adv) (fun s hs told pick => ?_) fun _ hs _ _ _ => ⟨q, _, rfl, .wait, (hs.set _ _).next, cont⟩
  have e2 : (Exits (env k d t) x false (s.set x 1) && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true := by simp [Exits, Guard.eval, TState.val, TState.set]
  change ((s.val (env k d t) y).bind fun A => ((env k d t).mbar (.sp .shared) A).bind fun l => ((s.val (env k d t) z).map some).bind fun _ => (some (s.set x 1)).bind fun s1 =>
    (guard ((Exits (env k d t) x false s1 && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true) : Option Unit).bind fun _ => (s.val (env k d t) p).bind fun B =>
      some ((⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test (.parity (Phase.odd .parity B))) (told.own 0)⟩], [.acc ⟨l, .read (.strong rd sc) (.wait (.parity (Phase.odd .parity B))) (told.own 1)⟩]], []⟩ : Rec), s1.adv)) = _
  rw [hs.opd h ha, Option.bind_some, h.mbOwn t ho, Option.bind_some, hs.opd h hu, Option.map_some, Option.bind_some, Option.bind_some, e2, hs.opd h hb]; rfl
/-- One look at a barrier: what it answers is any number. -/
theorem Go.query (h : Setup k d) {o o' x u r : Nat} {y p : Src Reg} {sc : Scope} {od : Bool} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .test sc x y .parity p)) (hi : i = pc) (hm : mm = m)
    (ha : opd (win t) b y = some (adr r o)) (hr : r = rk k t.1) (hb : opd (win t) b p = some u) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o) (hv : u = if od then 1 else 0)
    (cont : ∀ e, Go k d t a n (pc + 1) m cl q ((x, e) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .query o' od sc, false⟩ :: F) := by
  subst e hr
  obtain rfl : Phase.odd .parity u = od := by subst hv; cases od <;> rfl
  clear hv
  refine .one h hp hc hi hm nofun ⟨rfl, nofun⟩ (fun told _ => ⟨[[.acc ⟨mb t.1 o', .read (.strong .relaxed sc) (.test (.parity (Phase.odd .parity u))) (told.own 0)⟩]], []⟩)
    (fun s told pick => (s.set x (if (Cond.parity (Phase.odd .parity u)).eval (told.own 0) = some true then 1 else 0)).adv) (fun s hs told pick => ?_) fun _ hs _ _ _ => ⟨q, _, rfl, .query, (hs.set _ _).next, cont _⟩
  change ((s.val (env k d t) y).bind fun A => ((env k d t).mbar (.sp .shared) A).bind fun l => (some none : Option (Option Nat)).bind fun _ => (s.val (env k d t) p).bind fun B =>
    some ((⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test (.parity (Phase.odd .parity B))) (told.own 0)⟩]], []⟩ : Rec), (s.set x (if (Cond.parity (Phase.odd .parity B)).eval (told.own 0) = some true then 1 else 0)).adv)) = _
  rw [hs.opd h ha, Option.bind_some, h.mbOwn t ho, Option.bind_some, Option.bind_some, hs.opd h hb, Option.bind_some]
/-- An arrival's step, at a barrier that it finds in the block of rank `r`. -/
theorem arrive_step (h : Setup k d) {s : State} {told : Told} {pick : Pick} {r o x tx : Nat} {sp : Win} {y z : Src Reg} {wr : Wr} {sc : Scope} (hs : At s pc m cl q b) (hl : (env k d t).mbar sp (adr r o) = some (mb (bl k t.1 r) o))
    (ha : opd (win t) b y = some (adr r o)) (hb : opd (win t) b z = some tx) (ht : tx < 2 ^ 32) : Instr.step (env k d t) s told pick (.arrive (.strong (.relaxed, wr) sc) sp x y (.imm 1) z) =
      some (⟨[[.acc ⟨mb (bl k t.1 r) o, .rmw (.strong (.relaxed, wr) sc) (.mb 1 (tx : Nat)) (some .ret) (told.own 0)⟩]], []⟩, (s.set x (Phase.state (told.own 0) (pick.num 0))).adv) := by
  change ((s.val (env k d t) y).bind fun A => ((env k d t).mbar sp A).bind fun l => (some 1).bind fun k1 => (mbCount (k1 % 2 ^ 32)).bind fun c => (s.val (env k d t) z).bind fun B =>
    some ((⟨[[.acc ⟨l, .rmw (.strong (.relaxed, wr) sc) (.mb c.1 ((B % 2 ^ 32 : Nat))) (some .ret) (told.own 0)⟩]], []⟩ : Rec), (s.set x (Phase.state (told.own 0) (pick.num 0))).adv)) = _
  rw [hs.opd h ha, Option.bind_some, hl, Option.bind_some, Option.bind_some, show mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ from rfl, Option.bind_some, hs.opd h hb, Option.bind_some, Nat.mod_eq_of_lt ht]

theorem Setup.mbAll (h : Setup k d) (t : Thread k) {r o : Nat} (hr : r < 4) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) : (env k d t).mbar .cluster (adr r o) = some (mb (bl k t.1 r) o) := by
  rw [mb, by_]; exact h.bytesAll t hr ho.1 (by decide) ho.2 (by decide)

/-- An arrival, at a barrier of the block itself or of another in its cluster. -/
theorem Go.arrive (h : Setup k d) {r r' o o' x tx tx' : Nat} {sp : Win} {y z : Src Reg} {wr : Wr} {sc : Scope} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .arrive (.strong (.relaxed, wr) sc) sp x y (.imm 1) z)) (hi : i = pc) (hm : mm = m)
    (hs : sp = .sp .shared ∧ r = rk k t.1 ∨ sp = .cluster ∧ r < 4) (ha : opd (win t) b y = some (adr r o)) (hb : opd (win t) b z = some tx) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e1 : r' = r) (e2 : o' = o) (e3 : tx' = tx) (ht : tx < 2 ^ 32)
    (cont : ∀ e, Go k d t a n (pc + 1) m cl q ((x, e) :: b) F) (hl : le = true → q.fl = true := by exact nofun) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .arrive r' o' tx' wr sc, le⟩ :: F) := by
  subst e1 e2 e3
  have hb' : (env k d t).mbar sp (adr r' o') = some (mb (bl k t.1 r') o') := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, hr⟩
    · rw [h.mbOwn t ho, h.bl_rk t.1.isLt]
    · exact h.mbAll t hr ho
  exact .one h hp hc hi hm hl ⟨rfl, nofun⟩ _ (fun s _ _ => _) (fun s hs _ _ => arrive_step h hs hb' ha hb ht) fun _ hs _ _ _ => ⟨q, _, rfl, .arrive, (hs.set _ _).next, cont _⟩
theorem Go.arriveYes (h : Setup k d) {r r' o o' x tx tx' g w : Nat} {y z : Src Reg} {wr : Wr} {sc : Scope} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (some (g, true), .arrive (.strong (.relaxed, wr) sc) .cluster x y (.imm 1) z)) (hg : b.lookup g = some w) (hw : w ≠ 0) (hi : i = pc) (hm : mm = m)
    (hr : r < 4) (ha : opd (win t) b y = some (adr r o)) (hb : opd (win t) b z = some tx) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e1 : r' = r) (e2 : o' = o) (e3 : tx' = tx) (ht : tx < 2 ^ 32)
    (cont : ∀ e, Go k d t a n (pc + 1) m cl q ((x, e) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .arrive r' o' tx' wr sc, false⟩ :: F) := by
  subst e1 e2 e3
  exact .one h hp hc hi hm nofun ⟨rfl, nofun⟩ _ (fun s _ _ => _) (fun s hs _ _ => arrive_step h hs (h.mbAll t hr ho) ha hb ht) (fun _ hs _ _ _ => ⟨q, _, rfl, .arrive, (hs.set _ _).next, cont _⟩)
    fun s hs => by rw [hs.guard hg]; simp [hw]

/-! ## Numbers that a thread is told -/

/-- The `c`-th answer: it is the one of the list, or the list ends here. -/
theorem Go.answer (h : Setup k d) {c s x : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .shared) 16 [x] y)) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b y = some (adr (rk k t.1) (respAt s))) (hs : s < 2)
    (cont : Go k d t a n (pc + 1) m cl q ((x, a c) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .answer s c, false⟩ :: F) := by
  subst hi hm
  have key {s' : State} (hs' : At s' i mm cl q b) (told pick) := ld_step (told := told) (pick := pick) (ds := [x]) (hs'.opd h ha) (h.elemsOwn t (w := 16) (c := 1) (by unfold respAt smBytes; omega) (by decide) (by unfold respAt; omega) (by decide))
  refine .step h hp hc (fun s hs => ⟨.all, .all, _, _, key hs _ _⟩) fun s' r z hs' ⟨told, pick, hr⟩ => ?_
  cases (key hs' _ _).symm.trans hr
  have hz := (hs'.set x ((told.own 0).loaded 16 (pick.num 0))).next
  have e0 : got ((s'.set x ((told.own 0).loaded 16 (pick.num 0))).adv) = (told.own 0).loaded 16 (pick.num 0) := by
    unfold got
    rw [hz.pc, Nat.add_sub_cancel, hc]
    change (((s'.set x _).adv).regs x).getD 0 = _
    simp [TState.set, TState.adv]
  by_cases hy : (told.own 0).loaded 16 (pick.num 0) = a c
  · refine .inl ⟨some ⟨v, j, i, mm, .answer s c, false⟩, q, _, _, _, _, F, ?_, hz, ?_⟩
    · refine .did hs'.mt nofun .answer nofun ?_ nofun
      intro _ _ e1 _ y' e2
      cases e1
      have e3 : told.own 0 = .num y' := by injection e2 with e2; injection e2 with e2; injection e2 with e2; injection e2 with e2; injection e2 with _ e2; injection e2
      rw [e3] at hy; exact hy
    · change Go k d t a n (i + 1) mm cl q ((x, (told.own 0).loaded 16 (pick.num 0)) :: b) F
      rw [hy]; exact cont
  · exact .inr (.answer rfl fun e => hy (e0.symm.trans e))
/-- The base of Tensor Memory. -/
theorem Go.ptr (h : Setup k d) {x : Nat} {y : Src Reg} (hp : Nat.blt pc 1958 = true) (hc : text.line pc = (none, .ld .weak (.sp .shared) 4 [x] y)) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b y = some (adr (rk k t.1) ptrAt))
    (cont : ∀ e, Go k d t a n (pc + 1) m cl { q with ptr := e } ((x, e) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .ptr, false⟩ :: F) := by
  refine .one h hp hc hi hm nofun ⟨rfl, nofun⟩ _ (fun s told pick => _) (fun s hs told pick => ld_step (ds := [x]) (hs.opd h ha) (h.elemsOwn t (w := 4) (c := 1) (by decide) (by decide) (by decide) (by decide)))
    fun s hs told pick m0 => ⟨{ q with ptr := (told.own 0).loaded 4 (pick.num 0) }, _, rfl, .ptr rfl fun y hy => ?_, (hs.set x _).next.told rfl, cont _⟩
  change (told.own 0).loaded 4 (pick.num 0) = _
  rw [show told.own 0 = .num y from hy]; rfl

end Lachesis.GemmListener
