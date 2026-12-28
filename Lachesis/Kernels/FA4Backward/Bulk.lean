import Proofs.Kit.RealUnit
import Proofs.Kit.Separate
import Proofs.Kit.Param
import Proofs.Kit.Value.Final
import Proofs.Kit.Launch
import Proofs.Kit.Step

/-!
# The four-byte reductions of the backward pass

Keep the size symbolic through the instruction, the trace and the execution.
Index zero of the unit reads *all* source bytes. Each successor is one
relaxed system RMW and takes a different four-byte slice of that one read.
The index is a name in the unit and implies no ordering of the RMWs.
-/

namespace Lachesis.Backward.Bulk

variable {L : Type}

def word (ld : List L) (j : Nat) := (ld.drop (4 * j)).take 4

def update {E : Type} (ld : List L) (o : AtomOp) (v old : Val) (j : Nat) : Access L E .unit :=
  ⟨word ld j, .rmw (.strong (.relaxed, .relaxed) .sys)
    (.atom o [(v.part 32 j).getD 0] 4) none old⟩

def work (ls ld : List L) (n : Nat) (o : AtomOp) (v : Val) (old : Nat → Val) : List (Access L Nat .unit) :=
  ⟨ls, .read .weak (.feed .src) v⟩ :: (List.range n).map fun j => update ld o v (old j) j

def record (ls ld : List L) (n : Nat) (o : AtomOp) (v : Val) (old : Nat → Val) : StepOut L :=
  ⟨[[.issue .bulkGroup]], [work ls ld n o v old]⟩

variable {n j : Nat} {o : AtomOp} {v : Val}

section Records

variable {ls ld : List L} {old : Nat → Val}

section Step

variable {R : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}
  {dst src k : Src R} {told : Told} {pick : Pick}

/-- Inversion includes the successful address lookups and the exact return values. -/
theorem of_step (h : Instr.step env s told pick (.cpReduce dst src k o 4) = some (r, s')) :
    ∃ sz d a ls ld, s.val env k = some sz ∧ sz % 2^32 % 16 = 0 ∧ o.arity = 1 ∧
      s.val env dst = some d ∧ env.bytes (.sp .global) 16 (sz % 2^32) d = some ld ∧
      s.val env src = some a ∧ env.bytes (.sp .shared) 16 (sz % 2^32) a = some ls ∧
      r = record ls ld (sz % 2^32 / 4) o (told.unit 0 0) (fun j => told.unit 0 (j+1)) ∧
      s' = s.adv := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Option.guard_eq_some', Prod.mk.injEq] at h
  obtain ⟨sz, hk, _, ⟨h16, -, ho⟩, d, hd, ld, hld, a, hs, ls, hls, hr, hz⟩ := h
  exact ⟨sz, d, a, ls, ld, hk, h16, ho, hd, hld, hs, hls, hr.symm, hz.symm⟩

/-- Construction for any told values, with size in words. -/
theorem step {p a : Nat} (told : Told) (pick : Pick)
    (hd : s.val env dst = some p) (hs : s.val env src = some a) (hk : s.val env k = some (4*n))
    (hn : 4*n < 2^32) (h16 : 4*n % 16 = 0) (ho : o.arity = 1)
    (hld : env.bytes (.sp .global) 16 (4*n) p = some ld)
    (hls : env.bytes (.sp .shared) 16 (4*n) a = some ls) :
    Instr.step env s told pick (.cpReduce dst src k o 4) =
      some (record ls ld n o (told.unit 0 0) (fun j => told.unit 0 (j+1)), s.adv) := by
  have hg : 4*n % 16 = 0 ∧ 0 < 4 ∧ o.arity = 1 := ⟨h16, by decide, ho⟩
  have h4 : 4*n/4 = n := by omega
  simp only [Instr.step, hk, Option.bind_eq_bind, Option.bind_some, Nat.mod_eq_of_lt hn,
    guard, ite_eq_left hg, Option.pure_def, hd, hs, hld, hls, h4]
  rfl

/-- Once `step` applies at a line, neither failure transition is possible.
Conversely the read and each RMW can be told their values independently. -/
theorem next_iff (line : env.code[s.pc]? = some (none, .cpReduce dst src k o 4))
    (hs : ∀ t p, Instr.step env s t p (.cpReduce dst src k o 4) =
      some (record ls ld n o (t.unit 0 0) (fun j => t.unit 0 (j+1)), s.adv)) :
    Next env s r s' ↔ ∃ v old, r = record ls ld n o v old ∧ s' = s.adv := by
  constructor
  · rintro (h | h)
    · obtain ⟨t, p, ht⟩ := valid_line line h
      rw [hs] at ht
      have hr := Prod.mk.inj (Option.some.inj ht)
      exact ⟨_, _, hr.1.symm, hr.2.symm⟩
    · have hv := valid_of line (hs .all .all)
      cases h with
      | error _ _ stuck => exact absurd hv (stuck _ _)
      | unset _ stuck _ _ _ => exact absurd hv (stuck _ _)
  · rintro ⟨v, old, rfl, rfl⟩
    let t : Told := { Told.all with unit := fun _ m => match m with | 0 => v | j+1 => old j }
    exact .inl (valid_of line (hs t .all))

end Step

/-- Construct a large footprint from its pointwise address law. Alignment
of the first byte is checked at 16 bytes, irrespective of the transfer size. -/
theorem bytes {R : Type} {env : Env R L} {sp : Win} {p : Nat} {loc : Nat → L}
    (ha : (env.locate sp 16 p).isSome)
    (hl : ∀ b < 4*n, env.locate sp 1 (p+b) = some (loc b)) :
    env.bytes sp 16 (4*n) p = some ((List.range (4*n)).map loc) := by
  have h := Front.mapM_some (l := List.range (4*n)) (f := fun b => env.locate sp 1 (p+b))
    (g := loc) fun b hb => hl b (List.mem_range.mp hb)
  simp [Env.bytes, ha, h]

theorem get_update (hj : j < n) :
    (work ls ld n o v old)[j+1]? = some (update ld o v (old j) j) := by
  rw [work, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem closed : (record ls ld n o v old).Closed := by
  refine ⟨fun _ => ⟨.bulkGroup, [], rfl⟩, fun bs hb j fp s hj => ?_⟩
  simp only [record, List.mem_singleton] at hb
  subst bs
  cases j with
  | zero => simp [work] at hj
  | succ j =>
    have h := (List.getElem?_eq_some_iff.mp hj).1
    simp [work] at h
    rw [get_update h] at hj
    simp [update] at hj

theorem word_length (hlen : ld.length = 4*n) (hj : j < n) : (word ld j).length = 4 := by
  simp only [word, List.length_take, List.length_drop]
  omega

theorem word_byte {b : Nat} (hb : b < 4) : (word ld j)[b]? = ld[4*j+b]? := by
  rw [word, List.getElem?_take_of_lt hb, List.getElem?_drop]

theorem word_map {M : Type} (f : L → M) : word (ld.map f) j = (word ld j).map f := by
  apply List.ext_getElem?
  intro b
  simp only [word, List.getElem?_take, List.getElem?_drop, List.getElem?_map]
  split <;> rfl

theorem word_loc {R : Type} {env : Env R L} {sp : Win} {p al : Nat}
    (h : env.bytes sp al (4*n) p = some ld) (hj : j < n) :
    (word ld j).length = 4 ∧ ∀ b l, (word ld j)[b]? = some l →
      env.locate sp 1 (p + 4*j + b) = some l := by
  obtain ⟨hlen, hget⟩ := Env.bytes_get h
  have hl := word_length hlen hj
  refine ⟨hl, fun b l hb => ?_⟩
  have hlt := (List.getElem?_eq_some_iff.mp hb).1
  rw [hl] at hlt
  rw [word_byte hlt] at hb
  rw [Nat.add_assoc]
  exact hget _ _ hb

/-- Project to the four physical bytes named in the caller's accumulator.
The mapping premise is per address, so it also works on renamed runs. -/
theorem word_bytesAt {R : Type} {env : Env R L} {p : Nat} {a : Front.KLaunch}
    {f : L → Option Nat × Front.Loc}
    (h : env.bytes (.sp .global) 16 (4*n) p = some ld) (hj : j < n)
    (hm : ∀ b < 4*n, ∀ l, env.locate (.sp .global) 1 (p+b) = some l →
      ∃ z, a.allocLoc 1 (p+b) = some z ∧ f l = (none,z)) :
    ∃ ws, bytesAt a (p+4*j) 4 = some ws ∧ (word ld j).map f = ws.map (none, ·) := by
  obtain ⟨hl, hg⟩ := word_loc h hj
  have each (b : Nat) (hb : b < 4) : ∃ l z, (word ld j)[b]? = some l ∧
      a.allocLoc 1 (p+4*j+b) = some z ∧ f l = (none,z) := by
    have hi := List.getElem?_eq_getElem (show b < (word ld j).length by omega)
    have hb' := hg _ _ hi
    rw [Nat.add_assoc] at hb'
    obtain ⟨z, hz, he⟩ := hm _ (by omega) _ hb'
    exact ⟨_, z, hi, by rwa [Nat.add_assoc], he⟩
  have hs : (bytesAt a (p+4*j) 4).isSome := by
    apply Front.mapM_isSome
    intro b hb
    obtain ⟨_, z, -, hz, -⟩ := each b (List.mem_range.mp hb)
    exact Option.isSome_iff_exists.mpr ⟨z, hz⟩
  obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨ws, hw, ?_⟩
  unfold bytesAt at hw
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? hw
  apply List.ext_getElem
  · simp [hl, hlen]
  intro b hb hb'
  have hb4 : b < 4 := by simpa [hl] using hb
  obtain ⟨l, z, h₁, h₂, he⟩ := each b hb4
  have h₃ := hget b
  rw [List.getElem?_range hb4, Option.bind_some, h₂] at h₃
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hb, ← List.getElem?_eq_getElem hb',
    List.getElem?_map, List.getElem?_map, h₁, ← h₃, Option.map_some, Option.map_some, he]

/-- Disjoint words even when the element values agree. -/
theorem word_unique (hnd : ld.Nodup) {k : Nat} {l : L} (hj : l ∈ word ld j) (hk : l ∈ word ld k) :
    j = k := by
  have index : ∀ i, l ∈ word ld i → ∃ b < 4, ld[4*i+b]? = some l := by
    intro i hi
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.mp hi
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    simp only [word, List.length_take] at hlt
    have hb4 : b < 4 := by omega
    exact ⟨b, hb4, by rwa [← word_byte hb4]⟩
  obtain ⟨b, hb, h⟩ := index j hj
  obtain ⟨c, hc, h'⟩ := index k hk
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨_, e'⟩ := List.getElem?_eq_some_iff.mp h'
  have := (List.Nodup.getElem_inj_iff hnd).mp (e.trans e'.symm)
  omega

section Events

variable {Th Cta Clu R : Type} [Inhabited Cta] [Inhabited Clu] [Inhabited L] {host : HostProgram Clu L}
  {P : Prog Th Cta Clu L R host} {runs : Th → List (StepOut L)} {E : Type}
  {G : Exec (ids Th Cta Clu L host) E}

/-- The issuer, its unique shared read, and a bijection from the word
indices onto its remaining events. This also applies to joined launches. -/
theorem events (hx : P.Executes runs G) {t : Th} {i : Nat}
    (hr : (runs t)[i]? = some (record ls ld n o v old)) :
    ∃ (u r : E) (ev : Nat → E), G.ev u = .own t (t,i) 0 (.issue .bulkGroup) ∧
      G.ev r = .unit u ⟨ls, .read .weak (.feed .src) v⟩ ∧
      (∀ j < n, G.ev (ev j) = .unit u (update ld o v (old j) j)) ∧
      (∀ j < n, ∀ k < n, ev j = ev k → j = k) ∧
      (∀ e y, G.ev e = .own t (t,i) 0 y → e = u) ∧
      ∀ e b, G.ev e = .unit u b → e = r ∨ ∃ j < n, e = ev j := by
  classical
  obtain ⟨name, hinj, hcov, hn, -⟩ := hx
  have hown : ownAt runs t i 0 0 = some (.issue .bulkGroup) := by
    rw [ownAt, hr]
    rfl
  obtain ⟨u, hu⟩ := hcov (.own t i 0 0) (by simp [Prog.evAt, hown])
  let ix : Nat → E := fun m => if h : ∃ e, name e = .unit t i 0 m then h.choose else u
  have hix : ∀ m e, name e = .unit t i 0 m → ix m = e := fun m e he => by
    have h : ∃ e, name e = .unit t i 0 m := ⟨e, he⟩
    simp only [ix, h, ↓reduceDIte]
    exact hinj (h.choose_spec.trans he.symm)
  have atIndex : ∀ m b, (work ls ld n o v old)[m]? = some b →
      name (ix m) = .unit t i 0 m ∧
      G.ev (ix m) = .unit u ⟨b.fp, b.op.mapR ix⟩ := by
    intro m b hb
    obtain ⟨e, he⟩ := hcov (.unit t i 0 m) (by simp [Prog.evAt, hr, record, hb])
    obtain ⟨u', b', hev, hu', hb'⟩ := Prog.unit_ev hn he hr (b0 := b) (by simp [record, hb])
    rw [hix m e he, hev, hinj (hu'.trans hu.symm)]
    refine ⟨he, ?_⟩
    obtain ⟨fp, op⟩ := b'
    obtain ⟨fp0, op0⟩ := b
    cases op0 <;> cases op <;> simp [Op.mapR] at hb' ⊢ <;> simp [hb'.1, hb'.2]
    exact (hix _ _ hb'.2).symm
  have hupd (j : Nat) (hj : j < n) := atIndex (j+1) _ (get_update hj)
  refine ⟨u, ix 0, fun j => ix (j+1), Prog.ev_own hn hu hown,
    (atIndex 0 ⟨ls, .read .weak (.feed .src) v⟩ rfl).2, fun j hj => (hupd j hj).2,
    fun j hj k hk he => ?_, fun e y he => ?_, fun e b he => ?_⟩
  · have h := congrArg name he
    rw [(hupd j hj).1, (hupd k hk).1] at h
    simpa using h
  · obtain ⟨i', jj, hii, hnm, hjj⟩ := Prog.own_name hn he
    obtain rfl : i' = i := (Prod.mk.inj hii).2.symm
    obtain rfl : jj = 0 := by
      cases jj with
      | zero => rfl
      | succ jj => simp [ownAt, hr, record] at hjj
    exact hinj (hnm.trans hu.symm)
  · obtain ⟨t', i', u', m, rec', b', hnm, hr', hb', hi', -⟩ := Prog.unit_name hn he
    rw [hu] at hi'
    simp only [Name.own.injEq] at hi'
    obtain ⟨rfl, rfl, -, rfl⟩ := hi'
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    simp only [record, List.getElem?_cons_zero, Option.bind_some] at hb'
    have h := (List.getElem?_eq_some_iff.mp hb').1
    rcases m with _ | j
    · exact .inl (hix 0 e hnm).symm
    · exact .inr ⟨j, by simpa [work] using h, (hix _ e hnm).symm⟩

end Events

end Records

section Value

variable {I : Ids} {E : Type} {G : Exec I E} {r w e u : E} {ls ld : List I.Loc}
  {z : Val} {x y : Nat}

/-- Each physical byte of a nonaliasing destination is written by exactly
one event of this issue, even if its addend is zero. -/
theorem exactly_once {old : Nat → Val} {ev : Nat → E} {l : I.Loc}
    (hr : G.ev r = .unit u ⟨ls, .read .weak (.feed .src) v⟩)
    (hu : ∀ j < n, G.ev (ev j) = .unit u (update ld o v (old j) j))
    (hall : ∀ e b, G.ev e = .unit u b → e = r ∨ ∃ j < n, e = ev j)
    (hlen : ld.length = 4*n) (hnd : (ld.map I.byte).Nodup) (hl : l ∈ ld.map I.byte) :
    ∃! e, G.issueOf e = some u ∧ G.Writes e ∧ G.In e l := by
  have fp (k : Nat) (hk : k < n) : G.fp (ev k) = word (ld.map I.byte) k := by
    rw [word_map]
    exact Exec.fp_unit (hu k hk)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hl
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.length_map, hlen] at hlt
  have hj : i / 4 < n := by omega
  have hm : l ∈ word (ld.map I.byte) (i/4) := by
    apply List.mem_of_getElem? (i := i%4)
    rwa [word_byte (Nat.mod_lt _ (by decide)), show 4*(i/4) + i%4 = i by omega]
  refine ⟨ev (i/4), ⟨by rw [Exec.issueOf, hu _ hj], ?_, ?_⟩, ?_⟩
  · simp [Exec.Writes, Exec.acc?, hu _ hj, update, Op.writes]
  · rwa [Exec.In, fp _ hj]
  · rintro e ⟨he, hw, he'⟩
    obtain ⟨b, hb⟩ := Exec.unitOf_some he
    rcases hall e b hb with h | ⟨k, hk, h⟩ <;> subst e
    · simp [Exec.Writes, Exec.acc?, hr, Op.writes] at hw
    · rw [Exec.In, fp k hk] at he'
      exact congrArg ev (word_unique hnd he' hm)

/-- A single shared store feeds word `j` of the large source read, with the
four bytes in the significance order of the store. Only this word is needed. -/
theorem source (ha : G.Admitted) (hr : G.ev r = .unit u ⟨ls, .read .weak (.feed .src) v⟩)
    (hv : v.obj = false) (hw : G.wv w = .num y) (hy : y < 2^32)
    (hbytes : ∀ b < 4, ∃ l, G.rf w l r ∧ (G.fp r)[4*j+b]? = some l ∧
      (G.fp w)[b]? = some l ∧ (G.space l).bits = 8) :
    v.part 32 j = some y := by
  have hread : G.Reads r := by rw [Exec.Reads, Exec.acc?, hr]; rfl
  have hrv : G.rv r = v := by rw [Exec.rv, Exec.acc?, hr]; rfl
  have hret := ha.wf.rv_wf r hread
  rw [hrv] at hret
  rcases hret with ⟨ho, -⟩ | ⟨⟨N, rfl, -⟩, hp⟩
  · rw [hv] at ho; cases ho
  have h := mod_of_bytes (N / 256 ^ (4*j)) y 4 fun b hb => by
    obtain ⟨l, hrf, hi, hj, hs⟩ := hbytes b hb
    have hpart := (hp w l hrf).2 (4*j+b) b (y / 256 ^ b % 256) hi hj
      (by rw [hs, hw, part_eight])
    rw [hs, part_eight] at hpart
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact Option.some.inj hpart
  rw [Nat.mod_eq_of_lt (show y < 256^4 from hy)] at h
  change some (N / 2 ^ (32*j) % 2^32) = some y
  rw [show (2:Nat) ^ (32*j) = 256 ^ (4*j) by rw [pow_mul, pow_mul]; rfl]
  exact congrArg some h

/-- The RMW stays in its issuing CTA on global memory. -/
theorem cta {t : I.Th} {i : I.Rec} (hu : G.ev u = .own t i 0 (.issue .bulkGroup))
    (he : G.ev e = .unit u (update ld o v z j)) (hg : ∀ l ∈ word ld j, G.space l = .global) :
    G.ctaOf e = G.cta t := by
  have ht : G.thOf e = some t := by simp only [Exec.thOf, he, hu]
  have hf : (word ld j).find? (G.space · = .shared) = none := List.find?_eq_none.2 fun l hl => by
    rw [hg l hl]; simp
  simp only [Exec.ctaOf, he, ht, update, hf, Option.map_none, Option.getD_none]

theorem add_lt (ho : o = .alu (.flt .add Float.f32 1 .rn false false)) (x y : Nat) :
    o.apply x [y] < 2^32 := by
  subst o
  exact AluOp.gives_f32_lt (AluOp.gives_f32_apply .add .rn false false [x, y])

/-- Given the accumulator's preceding value, identify the update and its
result, including the `Upd.eval` truncations on both sides of the addition. -/
theorem add_value (ho : o = .alu (.flt .add Float.f32 1 .rn false false))
    (he : G.ev e = .unit u (update ld o v z j)) (hv : v.part 32 j = some y)
    (hr : G.rv e = .num x) (hx : x < 2^32) :
    G.fp e = (word ld j).map I.byte ∧
    G.acc? e = some ⟨.unit, .rmw (.strong (.relaxed, .relaxed) .sys) (.atom o [y] 4) none (.num x)⟩ ∧
    G.wv e = .num (o.apply x [y]) := by
  have hz : G.rv e = z := by rw [Exec.rv, Exec.acc?, he]; rfl
  rw [hr] at hz
  subst z
  refine ⟨Exec.fp_unit he, ?_, ?_⟩
  · simp only [Exec.acc?, he, update, hv, Option.getD_some]
  · simp only [Exec.wv, Exec.acc?, he, update, hv, Option.getD_some, Upd.eval,
      show 8*4 = 32 from rfl, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (add_lt ho x y)]

end Value

end Lachesis.Backward.Bulk
