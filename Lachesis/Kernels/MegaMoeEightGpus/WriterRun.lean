import Kernels.MegaMoeEightGpus.Writer
import Kernels.MegaMoeEightGpus.OrderOpening

/-!
# What a writer does, in any run

Every event of a launch `writer j r` is one of `WEvent`'s: its start, three reads of its parameters, one load of eight bytes of `source j r`, one store of the same number at the same place from `At.token` on in memory `r`, and its exit. No line fails, and from wherever a thread stands it can go on till it has exited (`Run.writer_goes`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-! ## Reads of what nobody writes -/

/-- **A read of bytes that nobody writes returns their initial numbers.** -/
theorem read_init {S : Launches} {C : Calls} {X : Run S C} {e : X.E} (f : Nat → Nat) (hr : X.H.Reads e) (hs : ∀ l, X.H.In e l → (X.H.space l).bits = 8)
    (hi : ∀ i l, (X.H.fp e)[i]? = some l → S.prog.init l = .num (f i) ∧ f i < 256 ∧ ∀ w, X.H.Writes w → X.H.In w l → X.H.IsInit w) :
    ∃ x, X.H.rv e = .num x ∧ x < 256 ^ (X.H.fp e).length ∧ ∀ i < (X.H.fp e).length, x / 256 ^ i % 256 = f i := by
  have src : ∀ i l, (X.H.fp e)[i]? = some l → ∃ z, X.H.rf z l e ∧ LeavesAt X z l (f i) ∧ X.H.ev z = .init l (.num (f i)) := by
    intro i l h
    obtain ⟨z, hz⟩ := X.ha.wf.rf_total e l hr (List.mem_of_getElem? h)
    obtain ⟨g1, -, g3, -⟩ := X.ha.wf.rf_wf z l e hz
    obtain ⟨h1, h2, h3⟩ := hi i l h
    obtain ⟨l', v, hv⟩ := h3 z g1 g3
    obtain ⟨z', hz'⟩ := X.inits l
    have : l' = l := by simpa [Exec.In, Exec.fp, hv, eq_comm] using g3
    subst this
    obtain rfl := init_unique hv hz'
    rw [h1] at hz'
    refine ⟨z, hz, ⟨g1, g3, fun k hk => ?_⟩, hz'⟩
    have hf : X.H.fp z = [l'] := by simp [Exec.fp, hz']
    rw [hf] at hk
    rcases k with _ | k <;> simp at hk
    have : X.H.wv z = .num (f i) := by simp [Exec.wv, hz']
    rw [this, part_eight, pow_zero, Nat.div_one, Nat.mod_eq_of_lt h2]
  rcases X.ha.wf.rv_wf e hr with ⟨ho, w, l, hw, hv⟩ | ⟨⟨x, hx, hb⟩, -⟩
  · obtain ⟨-, -, -, g4⟩ := X.ha.wf.rf_wf w l e hw
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 g4
    obtain ⟨z, hz, -, he⟩ := src i l hi'
    obtain rfl := X.ha.wf.rf_unique _ _ _ _ hz hw
    rw [hv] at ho
    simp [Exec.wv, he, Val.obj] at ho
  · refine ⟨x, hx, ?_, fun i hi' => ?_⟩
    · rw [width_sum hs] at hb
      rwa [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul]
    · have h := List.getElem?_eq_getElem hi'
      obtain ⟨z, hz, hl, -⟩ := src i _ h
      exact hl.read (hs _ (List.getElem_mem hi')) hz hx h

/-! ## The writers' lines write to global memory alone -/

def tame : Instr Reg → Bool
  | .alu .. | .ld .weak _ _ [_] _ | .bra _ | .exit | .asyncWait .start | .st .weak (.sp .global) 8 _ [_] => true
  | _ => false

theorem wtame : (List.range 16).all (fun i => tame (wline i).2) = true := by decide +kernel

theorem tame_rec {e : Env Reg Loc} {s s' : TState Reg} {q : StepOut Loc} (hc : ∀ x ∈ e.code, tame x.2 = true) (h : Next e s q s') :
    q.unit = [] ∧ ∀ st ∈ q.own, ∀ fp (o : Op Empty .thread), Ev.acc ⟨fp, o⟩ ∈ st → o.writes = true → ∀ l ∈ fp, ∃ m, e.locate (.sp .global) 1 m = some l := by
  have key : ∀ {s s'} {q : StepOut Loc}, Valid e s q s' → q.unit = [] ∧ ∀ st ∈ q.own, ∀ fp (o : Op Empty .thread), Ev.acc ⟨fp, o⟩ ∈ st → o.writes = true → ∀ l ∈ fp, ∃ m, e.locate (.sp .global) 1 m = some l := by
    intro s s' q v
    unfold Valid at v
    split at v
    · rename_i g i hl
      obtain ⟨told, pick, v⟩ := v
      have ht := hc _ (List.mem_of_getElem? hl)
      simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at v
      obtain ⟨b, -, v⟩ := v
      cases b with
      | false => cases v; simp
      | true =>
        simp only [ite_true] at v
        unfold tame at ht
        split at ht <;> rename_i hi <;> (try cases ht) <;> dsimp only at hi <;> subst hi
        · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at v
          obtain ⟨_, -, _, -, rfl, -⟩ := v; simp
        · simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at v
          obtain ⟨_, -, _, -, rfl, -⟩ := v
          refine ⟨rfl, fun st hst fp o hx ho => ?_⟩
          rw [List.mem_singleton] at hst; subst hst
          obtain ⟨_, -, hx⟩ := List.mem_map.1 hx
          cases hx; cases ho
        · cases v; simp
        · cases v; simp
        · cases v; simp
        · simp only [Instr.step, List.length_singleton, Env.elems_one, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at v
          obtain ⟨_, -, _, ⟨ls, hb, rfl⟩, _, -, rfl, -⟩ := v
          refine ⟨rfl, fun st hst fp o hx ho l hl' => ?_⟩
          rw [List.mem_singleton] at hst; subst hst
          obtain ⟨⟨l0, _⟩, h0, hx⟩ := List.mem_map.1 hx
          have := (List.of_mem_zip h0).1
          rw [List.mem_singleton] at this
          cases hx; subst this
          simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
          obtain ⟨_, -, hb⟩ := hb
          obtain ⟨_, -, hb⟩ := mapM_mem hb l hl'
          exact ⟨_, hb⟩
    · exact v.elim
  rcases h with h | h
  · exact key h
  · cases h with
    | error => exact ⟨rfl, fun st hst fp o hx => by simp [StepOut.fail] at hst; subst hst; simp at hx⟩
    | unset _ _ _ d _ =>
      obtain ⟨h1, h2⟩ := key d
      refine ⟨h1, fun st hst fp o hx => ?_⟩
      rcases List.mem_append.1 hst with hst | hst
      · exact h2 st hst fp o hx
      · rw [List.mem_singleton] at hst; subst hst; simp at hx

/-- The states that a thread's records pass. -/
theorem states {e : Env Reg Loc} : ∀ {rs : List (StepOut Loc)} {s z : TState Reg}, Issues e s rs z → ∃ st : Nat → TState Reg, st 0 = s ∧ st rs.length = z ∧ ∀ i q, rs[i]? = some q → Next e (st i) q (st (i + 1))
  | [], s, z, h => ⟨fun _ => s, rfl, h.symm, fun i q hq => by simp at hq⟩
  | r :: rs, s, z, ⟨v, h1, h2⟩ => by
    obtain ⟨st, h3, h4, h5⟩ := states h2
    refine ⟨fun i => if i = 0 then s else st (i - 1), rfl, by simpa using h4, fun i q hq => ?_⟩
    rcases i with _ | i
    · cases hq; simpa [h3] using h1
    · simpa using h5 i q (by simpa using hq)

namespace Run
variable {S : Launches} {C : Calls} (X : Run S C) {j r : Nat}

include X in
theorem wsetup {κ : Fin S.launches.length} (hk : κ.val = writer j r) (hr : r < 8) : WSetup ⟨S, κ⟩ C j r := by
  obtain ⟨ds, hc, ha, hd⟩ := X.hosted
  obtain ⟨w, d, rfl, hD⟩ := Decoded.all hd
  have hj : j < C.rows.length := by have := (X.launches κ).1; rwa [hk, (writer_call hr).1] at this
  obtain ⟨g, hg, hw, h⟩ := hc.writers j hj r hr
  have e : S.launches[κ] = g := by
    have h1 : S.launches[κ.val]? = some g := by rw [hk]; exact hg
    rw [List.getElem?_eq_getElem κ.isLt] at h1; exact Option.some.inj h1
  refine ⟨hk, hr, hc.mapped r hr r hr, ?_, (ha.2.1 _ (List.getElem_mem κ.isLt)).2.1, ?_⟩
  · show Writes C j r S.launches[κ]; rw [e]; exact h
  · show DecodedW S.launches[κ].d
    rw [e, show g.d = w from (Option.some.inj hw).symm]; exact hD.writer

end Run

/-- A thread of a writer. -/
def wdata (k : Job) (C : Calls) (r : Nat) (t : Thread k) : WData :=
  ⟨env k t, t.1.val, t.2.val, wnum t, wordsN, wdst C r, wsrc k, wpar k "words" 4, wpar k "dst" 8, wpar k "src" 8, word8 k 1 (8 * wnum t), word8 k 0 (At.token + 8 * wnum t)⟩

namespace WSetup
variable {k : Job} {C : Calls} {j r : Nat} (h : WSetup k C j r) (t : Thread k)
include h
theorem data : (wdata k C r t).Ok where
  code p hp := h.code_line t hp
  num := ⟨rfl, h.num_lt t, by show wordsN < _; rw [wordsN_eq]; decide⟩
  words := h.par_bytes t (i := 2) (v := ⟨"words", .param, 3 * 2 ^ 18, 4, 4, []⟩) rfl rfl (by decide) (by decide)
  dst := h.par_bytes t (i := 0) (v := ⟨"dst", .param, 2 ^ 18, 8, 8, []⟩) rfl rfl (by decide) (by decide)
  src := h.par_bytes t (i := 1) (v := ⟨"src", .param, 2 ^ 19, 8, 8, []⟩) rfl rfl (by decide) (by decide)
  to_ hx := (h.addrs t hx).1
  from_ hx := (h.addrs t hx).2

theorem tame_code : ∀ x ∈ (env k t).code, tame x.2 = true := by
  have b : ∀ x ∈ k.g.d.body, tame x.2 = true := by
    rw [h.dec.body]; intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact List.all_eq_true.1 wtame i hi
  rw [env_code]
  split
  · exact b
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact b x hx
    · simp at hx; rcases hx with rfl | rfl <;> rfl

/-- A parameter's bytes hold the argument. -/
theorem par_init {i : Nat} {v : Var} (hv : wpars[i]? = some v) (b : Nat) : k.prog.init (k.own (.byte v.name none b)) = .num (k.ℓ.arg i / 256 ^ b % 256) := by
  have : k.prog.init (k.own (.byte v.name none b)) = k.ℓ.init k.g.d (.byte v.name none b) := by
    show (((some k.κ.val).bind (k.S.launches[·]?)).elim _ _ : Val) = _
    rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
  rw [this]
  refine KLaunch.init_arg h.admits ?_ (by rw [h.params]; exact hv) b
  rw [h.params]; decide
theorem par_space_ {i : Nat} {v : Var} (hv : wpars[i]? = some v) (b : Nat) : (k.prog.space (k.own (.byte v.name none b))).bits = 8 := by
  have : k.prog.space (k.own (.byte v.name none b)) = k.g.d.V.spaceOf (.byte v.name none b) := by
    show (((some k.κ.val).bind (k.S.launches[·]?)).elim _ _ : Space) = _
    rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
  rw [this]; exact spaceOf_byte_bits ..
end WSetup

/-- What is known of record `i` of a writer's thread is there: all that the records before it issued. -/
def Before {S : Launches} {C : Calls} (X : Run S C) (t : Threads S) (i : Nat) : Prop := ∀ i' < i, ∀ {k' j : Nat} {z : Ev Loc}, ownAt X.all t i' k' j = some z → ∃ e, X.H.ev e = .own t (t, i') k' z

/-- How many records come before the text's: the wait for the start and the way to the first line. -/
def lead (j : Nat) : Nat := if j = 0 then 0 else 2

/-- The line of the `n`th record of the text, 15 for past its end. -/
def lineAt (x n : Nat) : Nat := if 7 ≤ n ∧ wordsN ≤ x then n + 7 else n

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {j r : Nat} {κ : Fin S.launches.length} (hk : κ.val = writer j r) (hr : r < 8) (t : Thread ⟨S, κ⟩)
include hk hr

/-- A writer's writes are to global memory. -/
theorem writer_heap {w : X.E} (ho : X.Of κ.val w) (hw : X.H.Writes w) : ∀ l, X.H.In w l → ∃ m b, l = (none, .heap m b) := by
  have h := X.wsetup hk hr
  obtain ⟨⟨κ', t⟩, ht, -, ⟨i, q, x, he⟩ | ⟨i, b, q, x, he, hi⟩⟩ := ho.cases
  · obtain rfl : κ' = κ := Fin.ext ht
    obtain ⟨m, j', hm, hx⟩ := X.own_at he
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨rec, hrec, st, hs, hj⟩ := hx
    obtain ⟨z, hz⟩ := X.issues ⟨κ', t⟩
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hrec
    have hf := (tame_rec (h.tame_code t) h2).2 st (List.mem_of_getElem? hs)
    cases x with
    | acc a =>
      have ha : a.op.writes = true := by
        obtain ⟨fp, op⟩ := a
        unfold Exec.Writes at hw
        rw [he] at hw
        cases op <;> simp [acc?, he, Op.writes, Op.mapR] at hw ⊢
      intro l hl
      rw [Exec.In, fp_own he] at hl
      obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨m, hm⟩ := hf a.fp a.op (List.mem_of_getElem? hj) ha l0 h0
      change (env ⟨S, κ'⟩ t).locate _ _ _ = _ at hm
      rw [h.glob t] at hm
      obtain ⟨l1, h1, rfl⟩ := Option.map_eq_some_iff.1 hm
      obtain ⟨a', _, -, -, -, rfl⟩ := allocLoc_byte h1
      exact ⟨_, _, byteOf_heap κ' _ _⟩
    | _ => unfold Exec.Writes at hw; rw [he] at hw; simp [acc?, he] at hw
  · exfalso
    obtain ⟨t', m, u, j', rec, b0, _, _, hrec, hb, hi', -, hbb⟩ := X.unit_at he
    obtain rfl : κ' = κ := Fin.ext ht
    rw [hi] at hi'
    obtain ⟨rfl, -⟩ := Event.own.inj hi'
    obtain ⟨z, hz⟩ := X.issues ⟨κ', t⟩
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hrec
    rw [(tame_rec (h.tame_code t) h2).1] at hb
    simp at hb

/-- **A parameter read returns the argument.** -/
theorem par_val {i n : Nat} {v : Var} (hv : wpars[i]? = some v) (hn : v.size = n) {e : X.E} {q q'} {u : Val} (he : X.H.ev e = .own ⟨κ, t⟩ q q' (.acc ⟨wpar ⟨S, κ⟩ v.name n, .read .weak .ret u⟩)) :
    u = .num ((⟨S, κ⟩ : Job).ℓ.arg i) ∧ ∀ m, Loaded n u m → m = (⟨S, κ⟩ : Job).ℓ.arg i := by
  have h := X.wsetup hk hr
  have hf : X.H.fp e = wpar ⟨S, κ⟩ v.name n := by
    rw [fp_own he]
    exact (List.map_congr_left fun l hl => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl; exact byteOf_own (S := S) (o := some κ.val) (l := .byte v.name none b) (by intro _ _ h; cases h)).trans (List.map_id _)
  have at_ {b : Nat} {l} (hb : (wpar ⟨S, κ⟩ v.name n)[b]? = some l) : l = (some κ.val, .byte v.name none b) := by
    simp only [wpar, List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hb'
    rw [List.getElem_range] at e; subst e; rfl
  obtain ⟨x, h1, h2, h3⟩ := read_init (X := X) (e := e) (fun b => (⟨S, κ⟩ : Job).ℓ.arg i / 256 ^ b % 256) (by simp [Exec.Reads, acc?, he, Op.reads, Op.mapR]) (fun l hl => by
      rw [Exec.In, hf] at hl
      obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hl
      rw [at_ hb]
      have : X.H.space = S.prog.space := by obtain ⟨_, -, -, -, -, -, -, h, -⟩ := X.he; exact h
      rw [this]; exact h.par_space_ hv b) (fun b l hb => by
      rw [hf] at hb
      rw [at_ hb]
      refine ⟨h.par_init hv b, Nat.mod_lt _ (by decide), fun w hw hl => ?_⟩
      by_contra hi
      have : ∃ m, X.Of m w := by
        have : ∃ t, X.H.thOf w = some t := by
          cases hw' : X.H.ev w with
          | init l v => exact (hi ⟨l, v, hw'⟩).elim
          | own t _ _ _ => exact ⟨t, by simp [thOf, hw']⟩
          | unit i b => obtain ⟨t, _, _, _, _, _, _, _, -, -, h, -⟩ := X.unit_at hw'; exact ⟨t, by simp [thOf, hw', h]⟩
        obtain ⟨t, ht⟩ := this; exact ⟨_, t, ht, rfl⟩
      obtain ⟨m, hm⟩ := this
      obtain rfl := own_alone hm (.inr hw) hl
      obtain ⟨_, _, e⟩ := writer_heap hk hr hm hw _ hl
      cases e)
  have hlen : (X.H.fp e).length = n := by rw [hf]; simp [wpar]
  have hrv : X.H.rv e = u := by simp [Exec.rv, acc?, he, Op.mapR]
  rw [hlen] at h2 h3
  have ha : (⟨S, κ⟩ : Job).ℓ.arg i < 256 ^ n := by
    have := KLaunch.field_arg h.admits (i := i) (q := v) (by rw [h.params]; exact hv)
    rw [hn, Nat.field] at this
    rw [← this]; exact Nat.mod_lt _ (by positivity)
  have hx : x = (⟨S, κ⟩ : Job).ℓ.arg i := by
    have := mod_of_bytes x ((⟨S, κ⟩ : Job).ℓ.arg i) n h3
    rwa [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt ha] at this
  rw [hrv] at h1
  subst h1
  refine ⟨by rw [hx], fun m hm => ?_⟩
  have hm : m = x % 2 ^ (8 * n) := hm
  rw [hm, pow_mul, show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_eq_of_lt h2, hx]

/-- **Where a writer's thread stands**, if all that it did before is there. -/
theorem walk {z : TState Reg} (hz : Issues (env ⟨S, κ⟩ t) (env ⟨S, κ⟩ t).start (X.all ⟨κ, t⟩) z) : ∃ st : Nat → TState Reg, st (X.all ⟨κ, t⟩).length = z ∧ (∀ i q, (X.all ⟨κ, t⟩)[i]? = some q → Next (env ⟨S, κ⟩ t) (st i) q (st (i + 1))) ∧
    ∀ i ≤ (X.all ⟨κ, t⟩).length, Before X ⟨κ, t⟩ i → (i < lead j → (st i).regs = (env ⟨S, κ⟩ t).initial ∧ (st i).pc = 16 + i) ∧
      ∀ n, i = lead j + n → (lineAt (wnum t) n = 15 ∧ (st i).pc = (env ⟨S, κ⟩ t).code.length) ∨ ∃ v, (wdata ⟨S, κ⟩ C r t).At v (lineAt (wnum t) n) (st i) ∧
        (lineAt (wnum t) n = 13 → ∃ u, (X.all ⟨κ, t⟩)[i - 1]? = some (ldRec (word8 ⟨S, κ⟩ 1 (8 * wnum t)) u) ∧ Loaded 8 u v) := by
  have h := X.wsetup hk hr
  have ok := h.data t
  obtain ⟨st, h0, hl, hs⟩ := states hz
  refine ⟨st, hl, hs, fun i => ?_⟩
  have first {s : TState Reg} (hi : s.regs = (env ⟨S, κ⟩ t).initial) (hp : s.pc = 0) : (wdata ⟨S, κ⟩ C r t).At 0 0 s := by
    refine ⟨hp, by decide, ?_, by omega⟩
    rw [hi, h.initial t]
    simp [WData.live, wdata]
  induction i with
  | zero =>
    intro _ _
    have hp : (st 0).pc = if j = 0 then 0 else 16 := by rw [h0]; exact h.entry t
    refine ⟨fun lt => ?_, fun n hn => ?_⟩
    · have : j ≠ 0 := by rintro rfl; simp [lead] at lt
      exact ⟨by rw [h0]; rfl, by rw [hp, ite_eq_right this]⟩
    · have hj : j = 0 := by unfold lead at hn; split at hn <;> omega
      obtain rfl : n = 0 := by omega
      rw [ite_eq_left hj] at hp
      exact .inr ⟨0, first (by rw [h0]; rfl) hp, by simp [lineAt]⟩
  | succ i ih =>
    intro hi hb
    obtain ⟨ih1, ih2⟩ := ih (by omega) fun i' h' => hb i' (by omega)
    have hq := List.getElem?_eq_getElem (show i < (X.all ⟨κ, t⟩).length by omega)
    have nx := hs i _ hq
    generalize (X.all ⟨κ, t⟩)[i] = q at hq nx
    by_cases hlead : i < lead j
    · obtain ⟨g1, g2⟩ := ih1 hlead
      have hj : j ≠ 0 := by rintro rfl; simp [lead] at hlead
      have l2 : lead j = 2 := ite_eq_right hj
      rw [l2] at hlead ⊢
      obtain ⟨w1, w2⟩ := h.wait_line t hj
      rcases i with _ | _ | i
      · obtain ⟨⟨_, _, a⟩, b⟩ := has_start (e := env ⟨S, κ⟩ t) (s := st 0) (by rw [g2]; exact w1)
        obtain ⟨-, e⟩ := b _ _ (nx.valid a)
        rw [e]
        exact ⟨fun _ => ⟨g1, by simp [TState.adv, g2]⟩, fun n hn => by omega⟩
      · obtain ⟨⟨_, _, a⟩, b⟩ := has_bra (e := env ⟨S, κ⟩ t) (s := st 1) (g := none) (b := true) (p := 0) (by rw [g2]; exact w2) rfl
        obtain ⟨-, e⟩ := b _ _ (nx.valid a)
        rw [e]
        exact ⟨fun h => by omega, fun n hn => by
          obtain rfl : n = 0 := by omega
          exact .inr ⟨0, first g1 rfl, by simp [lineAt]⟩⟩
      · omega
    · refine ⟨fun h => by omega, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hin : i = lead j + n := by omega
      rcases ih2 n hin with ⟨-, hp⟩ | ⟨v, at_, -⟩
      · -- nothing follows an exit
        have hx : (env ⟨S, κ⟩ t).code[(st i).pc]? = none := by rw [hp]; simp
        generalize st (i + 1) = s' at nx
        rcases nx with nx | nx
        · simp [Valid, hx] at nx
        · cases nx <;> simp_all
      · obtain ⟨⟨_, _, a⟩, b⟩ := WData.next ok at_
        have w := b _ _ (nx.valid a)
        have ev {e : List Loc × Val} (he : q = ldRec e.1 e.2) : ∃ f, X.H.ev f = .own ⟨κ, t⟩ (⟨κ, t⟩, i) 0 (.acc ⟨e.1, .read .weak .ret e.2⟩) :=
          hb i (by omega) (j := 0) (by simp [ownAt, hq, he, ldRec])
        obtain ⟨a0, a1, a2⟩ := h.args
        have hle := at_.le
        have hbe := at_.below
        have nm : (wdata ⟨S, κ⟩ C r t).x = wnum t ∧ (wdata ⟨S, κ⟩ C r t).N = wordsN := ⟨rfl, rfl⟩
        rw [nm.1, nm.2] at hbe
        have done {p : Nat} (e : lineAt (wnum t) (n + 1) = p) (hp : p ≠ 13) {v s} (w : (wdata ⟨S, κ⟩ C r t).At v p s) : (lineAt (wnum t) (n + 1) = 15 ∧ s.pc = (env ⟨S, κ⟩ t).code.length) ∨ ∃ v, (wdata ⟨S, κ⟩ C r t).At v (lineAt (wnum t) (n + 1)) s ∧
            (lineAt (wnum t) (n + 1) = 13 → ∃ u, (X.all ⟨κ, t⟩)[i + 1 - 1]? = some (ldRec (word8 ⟨S, κ⟩ 1 (8 * wnum t)) u) ∧ Loaded 8 u v) :=
          .inr ⟨v, by rw [e]; exact w, fun h => (hp (e.symm.trans h)).elim⟩
        have la : lineAt (wnum t) n = if 7 ≤ n ∧ wordsN ≤ wnum t then n + 7 else n := rfl
        have la' : lineAt (wnum t) (n + 1) = if 7 ≤ n + 1 ∧ wordsN ≤ wnum t then n + 1 + 7 else n + 1 := rfl
        have par0 : ∀ {f : X.E} {q q'} {u : Val}, X.H.ev f = .own ⟨κ, t⟩ q q' (.acc ⟨wpar ⟨S, κ⟩ "dst" 8, .read .weak .ret u⟩) → ∀ m, Loaded 8 u m → m = wdst C r := fun hf m lo =>
          ((par_val hk hr t (i := 0) (v := ⟨"dst", .param, 2 ^ 18, 8, 8, []⟩) rfl rfl hf).2 m lo).trans a0
        have par1 : ∀ {f : X.E} {q q'} {u : Val}, X.H.ev f = .own ⟨κ, t⟩ q q' (.acc ⟨wpar ⟨S, κ⟩ "src" 8, .read .weak .ret u⟩) → ∀ m, Loaded 8 u m → m = wsrc ⟨S, κ⟩ := fun hf m lo =>
          ((par_val hk hr t (i := 1) (v := ⟨"src", .param, 2 ^ 19, 8, 8, []⟩) rfl rfl hf).2 m lo).trans a1
        have par2 : ∀ {f : X.E} {q q'} {u : Val}, X.H.ev f = .own ⟨κ, t⟩ q q' (.acc ⟨wpar ⟨S, κ⟩ "words" 4, .read .weak .ret u⟩) → ∀ m, Loaded 4 u m → m = wordsN := fun hf m lo =>
          ((par_val hk hr t (i := 2) (v := ⟨"words", .param, 3 * 2 ^ 18, 4, 4, []⟩) rfl rfl hf).2 m lo).trans a2
        by_cases big : 7 ≤ n ∧ wordsN ≤ wnum t
        · rw [ite_eq_left big] at la
          obtain rfl : n = 7 := by omega
          rw [la] at w
          have w : _ ∧ _ := w
          exact .inl ⟨by rw [la', ite_eq_left ⟨by omega, big.2⟩], w.2⟩
        · rw [ite_eq_right big] at la
          rw [la] at w hle hbe
          have next {p : Nat} (e : n = p) (lt : p < 6 ∨ 7 ≤ p) : lineAt (wnum t) (n + 1) = p + 1 := by
            rw [la', ite_eq_right (by omega)]; omega
          clear la la'
          interval_cases n
          case «4» =>
            obtain ⟨u, m, hq', lo, w⟩ : ∃ u m, _ ∧ _ ∧ _ := w
            obtain ⟨f, hf⟩ := ev (e := (_, u)) hq'
            exact done (next rfl (by omega)) (by decide) (w (par2 hf m lo))
          case «6» =>
            have w : _ ∧ _ := w
            have w := w.2
            rw [nm.1, nm.2] at w
            by_cases k : wordsN ≤ wnum t
            · rw [ite_eq_left k] at w
              exact done (by rw [lineAt, ite_eq_left ⟨by omega, k⟩]) (by decide) w
            · rw [ite_eq_right k] at w
              exact done (by rw [lineAt, ite_eq_right (by omega)]) (by decide) w
          case «7» =>
            obtain ⟨u, m, hq', lo, w⟩ : ∃ u m, _ ∧ _ ∧ _ := w
            obtain ⟨f, hf⟩ := ev (e := (_, u)) hq'
            exact done (next rfl (by omega)) (by decide) (w (par0 hf m lo))
          case «8» =>
            obtain ⟨u, m, hq', lo, w⟩ : ∃ u m, _ ∧ _ ∧ _ := w
            obtain ⟨f, hf⟩ := ev (e := (_, u)) hq'
            exact done (next rfl (by omega)) (by decide) (w (par1 hf m lo))
          case «12» =>
            obtain ⟨u, m, hq', lo, w⟩ : ∃ u m, _ ∧ _ ∧ _ := w
            refine .inr ⟨m, by rw [next rfl (by omega)]; exact w, fun _ => ⟨u, ?_, lo⟩⟩
            rw [Nat.add_sub_cancel, hq, hq']; rfl
          case «14» =>
            have w : _ ∧ _ := w
            exact .inl ⟨next rfl (by omega), w.2⟩
          all_goals
            have w : _ ∧ _ := w
            exact done (next rfl (by omega)) (by decide) w.2

end Run
end Lachesis.MegaMoeEightGpus
