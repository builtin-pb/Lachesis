import Kernels.GatedDelta.Block

/-! # A checked list of actions is a walk -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m pc D : Nat} {F F' : Nat → Nat} {q : Tree} {σ σ' : Ctl}

/-! ## The register file as a bank -/

theorem bank_reg {r : Nat} (hr : D.testBit r = true) : (bank D F).lookup r = some (F r) := by rw [bank_lookup, ite_eq_left hr]

theorem bank_opd {a : Src Nat} (ha : ∀ r ∈ srcRegs a, D.testBit r = true) : opd 0 (bank D F) a = some (look F a) := by
  cases a with
  | reg r => exact bank_reg (ha r (.head _))
  | imm => rfl
  | shared => simp [opd, look]
  | disp r w j => simp only [opd, look, bank_reg (ha r (.head _))]; rfl

theorem bank_vals : ∀ {as : List (Src Nat)}, (∀ r ∈ as.flatMap srcRegs, D.testBit r = true) → vals 0 (bank D F) as = some (as.map (look F))
  | [], _ => rfl
  | a :: as, h => by
    have h1 := bank_opd (F := F) (a := a) fun r hr => h r (List.mem_flatMap.2 ⟨a, .head _, hr⟩)
    have h2 := bank_vals (as := as) fun r hr => h r (by rw [List.flatMap_cons]; exact List.mem_append_right _ hr)
    simp only [vals, h1, h2, List.map_cons]

/-- Any registers that agree with a file where it is written will do. -/
theorem at_file {b : Regs} {s : State} (hs : At (fun _ => True) s pc m b)
    (hb : ∀ r, D.testBit r = true → b.lookup r = some (F r)) : At (fun _ => True) s pc m (bank D F) :=
  ⟨hs.pc, hs.mt, (fun r v hr => by
    rw [bank_lookup] at hr
    split at hr
    · next h => cases hr; exact hs.kn (hb r h)
    · cases hr), trivial⟩

theorem Walk.file {b : Regs} (cont : Walk (env k d t) n pc m (bank D F) q)
    (hb : ∀ r, D.testBit r = true → b.lookup r = some (F r)) : Walk (env k d t) n pc m b q := fun s hs => cont s (at_file hs hb)

theorem lookup_rev {l : Regs} {r : Nat} (hr : r ∈ l.map Prod.fst) : ∃ v, l.reverse.lookup r = some v := by
  have : r ∈ l.reverse.map Prod.fst := by simpa using hr
  clear hr
  generalize l.reverse = b at this
  induction b with
  | nil => cases this
  | cons x b ih =>
    rw [show x = (x.1, x.2) from rfl, List.lookup_cons]
    split
    · exact ⟨_, rfl⟩
    · next h => exact ih (by
        rcases List.mem_cons.1 this with rfl | h'
        · simp at h
        · exact h')

theorem lookup_off {l : Regs} {r : Nat} (h : r ∉ l.map Prod.fst) : l.reverse.lookup r = none := by
  cases e : l.reverse.lookup r with
  | none => rfl
  | some v =>
    obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e
    exact (h (List.mem_map.2 ⟨(r, v), List.mem_reverse.1 (by rw [e]; simp), rfl⟩)).elim

theorem over_off {l : Regs} {r : Nat} (h : r ∉ l.map Prod.fst) : over F l r = F r := by
  simp [over, lookup_off h]

theorem at_over {l : Regs} {ds : List Nat} {s : State} (hl : l.map Prod.fst = ds)
    (hs : At (fun _ => True) s pc m (l.reverse ++ bank D F)) : At (fun _ => True) s pc m (bank (bits1 ds D) (over F l)) := by
  subst hl
  refine at_file hs fun r hr => ?_
  rw [List.lookup_append]
  by_cases h : r ∈ l.map Prod.fst
  · obtain ⟨v, hv⟩ := lookup_rev h
    simp [over, hv]
  · simp [over, lookup_off h, bank_reg ((bits1_bit.1 hr).resolve_right h)]

theorem Walk.over {l : Regs} {ds : List Nat} (hl : l.map Prod.fst = ds)
    (cont : Walk (env k d t) n pc m (bank (bits1 ds D) (over F l)) q) :
    Walk (env k d t) n pc m (l.reverse ++ bank D F) q := fun s hs => cont s (at_over hl hs)

theorem look_over {l : Regs} {a : Src Nat} (h : ∀ r ∈ srcRegs a, r ∉ l.map Prod.fst) : look (over F l) a = look F a := by
  cases a with
  | reg r => exact over_off (h r (.head _))
  | disp r w j => simp only [look, over_off (h r (.head _))]
  | _ => rfl

theorem looks_over {l : Regs} {as : List (Src Nat)} (h : ∀ r ∈ as.flatMap srcRegs, r ∉ l.map Prod.fst) :
    as.map (look (over F l)) = as.map (look F) :=
  List.map_congr_left fun a ha => look_over fun r hr => h r (List.mem_flatMap.2 ⟨a, ha, hr⟩)

namespace Ctl

theorem opd_look (ag : σ.Agree F) {a : Src Nat} {v : Nat} (h : σ.opd a = some v) :
    (∀ r ∈ srcRegs a, σ.D.testBit r = true) ∧ look F a = v := by
  cases a with
  | reg r =>
    simp only [Ctl.opd] at h
    split at h
    · next hc => rw [bit_eq] at hc; cases h; exact ⟨fun x hx => by cases List.mem_singleton.1 hx; exact (ag r hc).1, (ag r hc).2⟩
    · cases h
  | imm => cases h; exact ⟨fun _ hx => (List.not_mem_nil hx).elim, rfl⟩
  | shared => cases h; exact ⟨fun _ hx => (List.not_mem_nil hx).elim, rfl⟩
  | disp r w j =>
    simp only [Ctl.opd] at h
    split at h
    · next hc =>
      rw [bit_eq] at hc; cases h
      exact ⟨fun x hx => by cases List.mem_singleton.1 hx; exact (ag r hc).1, by rw [look, (ag r hc).2]⟩
    · cases h

theorem opd_bank (ag : σ.Agree F) {a : Src Nat} {v : Nat} (h : σ.opd a = some v) :
    Flow.opd 0 (bank σ.D F) a = some v := by
  obtain ⟨h1, h2⟩ := opd_look ag h
  rw [bank_opd h1, h2]

theorem vals_look (ag : σ.Agree F) : ∀ {as : List (Src Nat)} {ns : List Nat}, σ.vals as = some ns → as.map (look F) = ns
  | [], _, h => by cases h; rfl
  | a :: as, ns, h => by
    unfold Ctl.vals at h
    split at h
    · next v hv =>
      obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [List.map_cons, (opd_look ag hv).2, vals_look ag hvs]
    · cases h

theorem has_iff {rs : List Nat} : σ.has rs = true ↔ ∀ r ∈ rs, σ.D.testBit r = true := by simp [has, bit_eq]
theorem fresh_iff {rs : List Nat} : σ.fresh rs = true ↔ ∀ r ∈ rs, σ.D.testBit r = false := by
  simp [Ctl.fresh, bit_eq]

theorem Agree.next (ag : σ.Agree F) {l : Regs} {ds : List Nat} (hl : l.map Prod.fst = ds) (hf : σ.fresh ds = true) :
    (σ.next ds).Agree (over F l) := fun r hr => by
  subst hl
  obtain ⟨h1, h2⟩ := ag r hr
  refine ⟨bits1_bit.2 (.inl h1), ?_⟩
  rw [over_off, h2]; rfl
  intro hm
  rw [fresh_iff.1 hf r hm] at h1
  cases h1

theorem bit_off {S x r : Nat} : (S &&& (S ^^^ 2 ^ x)).testBit r = true → S.testBit r = true ∧ r ≠ x := by
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e : r = x
  · subst e; cases S.testBit r <;> simp
  · simp only [Ne.symm e, decide_false]; cases S.testBit r <;> simp [e]

theorem Agree.same (ag : σ.Agree F) : (σ.next []).Agree F := ag

/-! ## A silent line -/

theorem eqAt_congr {p : Nat} (h : ∀ r ∈ lineOut (line p).2 ++ lineIn (line p).2, F' r = F r) (he : eqAt F p) : eqAt F' p := by
  have src : ∀ a : Src Nat, (∀ r ∈ srcRegs a, F' r = F r) → look F' a = look F a := fun a ha => by
    cases a with
    | reg r => exact ha r (.head _)
    | disp r w j => simp only [look, ha r (.head _)]
    | _ => rfl
  have srcs : ∀ as : List (Src Nat), (∀ r ∈ as.flatMap srcRegs, F' r = F r) → as.map (look F') = as.map (look F) := fun as ha =>
    List.map_congr_left fun a hm => src a fun r hr => ha r (List.mem_flatMap.2 ⟨a, hm, hr⟩)
  unfold eqAt at he ⊢
  generalize (line p).2 = i at h he
  split at he
  · rename_i o x as
    simp only [srcs as fun r hr => h r (List.mem_append_right _ hr), h x (.head _)]
    exact he
  · rename_i g f x as
    simp only [srcs as fun r hr => h r (List.mem_append_right _ hr), h x (.head _)]
    exact he
  · rename_i w x y a
    simp only [src a fun r hr => h r (List.mem_append_right _ hr), h x (.head _), h y (.tail _ (.head _))]
    exact he
  · trivial

/-- What one silent line does to a state that has the file `F`. -/
def Did (σ' : Ctl) (F F1 : Nat → Nat) (dr : Bool) (p m : Nat) (z : State) : Prop :=
  At (fun _ => True) z σ'.pc m (bank σ'.D F1) ∧ σ'.Agree F1 ∧ (∀ r, r ∉ out p → F1 r = F r) ∧ (dr = false → eqAt F1 p)

theorem line_ok (h : Setup k d) {dr : Bool} {s : State} (hp : Nat.blt σ.pc Site.length = true)
    (hl : σ.silent dr (line σ.pc) = some σ') (ag : σ.Agree F) (hs : At (fun _ => True) s σ.pc m (bank σ.D F)) :
    (∃ r z, Valid (env k d t) s r z) ∧
    ∀ r z, Valid (env k d t) s r z → r = ⟨[], []⟩ ∧ ∃ F1, Did σ' F F1 dr σ.pc m z := by
  have fetch := hs.fetch (h.ofText t) hp rfl
  have ho : out σ.pc = lineOut (line σ.pc).2 := rfl
  have eq (F1 : Nat → Nat) : eqAt F1 σ.pc = eqAt F1 σ.pc := rfl
  unfold Did
  conv at eq => intro F1; rhs; unfold eqAt
  simp only [ho, eq]
  generalize line σ.pc = i at hl fetch
  have text := h.ofText t
  unfold silent at hl
  simp only [bit_eq] at hl
  split at hl
  · -- arithmetic
    rename_i o x as
    split at hl
    · rename_i hk
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', has_iff] at hk
      obtain ⟨⟨⟨len, hg⟩, hin⟩, -⟩ := hk
      have hv := bank_vals (F := F) hin
      obtain ⟨v0, hv0⟩ := gives_some hg (as.map (look F))
      refine ⟨(alu_can text hs hv len hv0).valid fetch rfl, fun r z hz => ?_⟩
      obtain ⟨rfl, v, gv, az⟩ := alu_did text hs hv len (took fetch rfl hz)
      refine ⟨rfl, over F [(x, v)], ?_⟩
      have az := at_over (l := [(x, v)]) rfl az
      have off : ∀ r, r ∉ lineOut (.alu o x as) → over F [(x, v)] r = F r := fun r hr => over_off hr
      have hx : over F [(x, v)] x = v := by simp [over]
      have eqn : σ.D.testBit x = false → o.gives (as.map (look (over F [(x, v)]))) (over F [(x, v)] x) = true := fun hd => by
        rw [hx, looks_over fun r hr hm => ?_]
        · exact gv
        cases List.mem_singleton.1 hm
        rw [hin _ hr] at hd
        cases hd
      split at hl
      · rename_i ns hns
        have hns : sure o = true ∧ σ.vals as = some ns := by
          split at hns
          · next hs => exact ⟨hs, hns⟩
          · cases hns
        split at hl
        · cases hl
        rename_i small
        rw [Bool.not_eq_true', Bool.not_eq_false, Nat.blt_eq] at small
        have vn : v = o.apply ns := by
          rw [← vals_look ag hns.2]
          exact (gives_apply (sure_none hns.1 _)).1 gv
        have ag' : ∀ r, (σ.C ||| 2 ^ x).testBit r = true → (σ.D ||| 2 ^ x).testBit r = true ∧
            over F [(x, v)] r = slot (putIn σ.B x (o.apply ns)) r := fun r hr => by
          by_cases e : r = x
          · cases e
            exact ⟨bit_or.2 (.inr rfl), by rw [slot_putIn small, ite_eq_left rfl, hx, vn]⟩
          · obtain ⟨h1, h2⟩ := ag r ((bit_or.1 hr).resolve_right e)
            exact ⟨bit_or.2 (.inl h1), by rw [slot_putIn small, ite_eq_right e, off r (by simpa [lineOut] using e), h2]⟩
        split at hl
        · next hd => cases hl; exact ⟨az, ag', off, fun h => by rw [hd] at h; cases h⟩
        · split at hl
          · cases hl
          · next hd => cases hl; exact ⟨az, ag', off, fun _ => eqn (by simpa using hd)⟩
      · split at hl
        · cases hl
        · next hd =>
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hd
          cases hl
          exact ⟨az, ag.next (l := [(x, v)]) rfl (by simpa [Ctl.fresh, bit_eq, lineOut] using hd.2), off, fun _ => eqn hd.2⟩
    · cases hl
  · -- an approximation
    rename_i g f x as
    split at hl
    · rename_i hk
      cases hl
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', has_iff] at hk
      obtain ⟨⟨⟨⟨len, hin⟩, hd⟩, -⟩, hdr⟩ := hk
      have hv := hs.kn.opds text (bank_vals (F := F) hin)
      obtain ⟨v0, hv0⟩ := Float.holds_total g f (as.map (look F))
      refine ⟨by
        classical
        exact Can.valid fetch rfl ⟨.all, ⟨fun _ => 0, fun g' f' xs => if h : Float.Holds g' f' xs v0 then some ⟨v0, h⟩ else none⟩,
          ⟨[], []⟩, (s.set x v0).adv, by simp [Instr.step, hv, len, guard, hv0]⟩, fun r z hz => ?_⟩
      obtain ⟨u, c, hc⟩ := took fetch rfl hz
      simp only [Instr.step, hv, len, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨_, -, ⟨v, gv⟩, -, rfl, rfl⟩ := hc
      have az := at_over (l := [(x, v)]) rfl (hs.set x v).next
      have off : ∀ r, r ∉ lineOut (.approx g f x as) → over F [(x, v)] r = F r := fun r hr => over_off hr
      refine ⟨rfl, over F [(x, v)], az, fun r hr => ?_, off, fun _ => ?_⟩
      · obtain ⟨hr, ne⟩ := bit_off hr
        obtain ⟨h1, h2⟩ := ag r hr
        exact ⟨bits1_bit.2 (.inl h1), (off r (by simpa [lineOut] using ne)).trans h2⟩
      change Float.Holds g f (as.map (look (over F [(x, v)]))) (over F [(x, v)] x)
      rw [looks_over fun r hr hm => ?_, show over F [(x, v)] x = v by simp [over]]
      · exact gv
      cases List.mem_singleton.1 hm
      rw [List.contains_iff_mem.2 hr] at hd
      cases hd
    · cases hl
  · -- an unpacking
    rename_i w x y a
    split at hl
    · rename_i hk
      cases hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', has_iff, bne_iff_ne] at hk
      obtain ⟨⟨⟨⟨⟨⟨hin, hx⟩, hy⟩, -⟩, -⟩, ne⟩, -⟩ := hk
      have hv := hs.kn.opd text (bank_opd (F := F) hin)
      have key : ∀ u v, Instr.step (env k d t) s u v (.unpack w [x, y] a) =
          some (⟨[], []⟩, ((s.set x (bits (look F a) 0 w)).set y (bits (look F a) w w)).adv) := fun _ _ => by simp [Instr.step, hv]
      refine ⟨Can.valid fetch rfl ⟨.all, .all, _, _, key _ _⟩, fun r z hz => ?_⟩
      obtain ⟨u, c, hc⟩ := took fetch rfl hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key _ _).symm.trans hc))
      let l : Regs := [(x, bits (look F a) 0 w), (y, bits (look F a) w w)]
      have az := at_over (l := l) rfl ((hs.set x (bits (look F a) 0 w)).set y (bits (look F a) w w)).next
      refine ⟨rfl, over F l, az, ag.next (l := l) rfl (by simpa [Ctl.fresh, bit_eq, lineOut] using ⟨hx, hy⟩), fun r hr => over_off hr, fun _ => ?_⟩
      have la : look (over F l) a = look F a := look_over fun r hr hm => by
        have := hin r hr
        rcases List.mem_cons.1 hm with rfl | hm
        · rw [hx] at this; cases this
        · cases List.mem_singleton.1 hm; rw [hy] at this; cases this
      refine ⟨?_, ?_⟩
      · rw [la]; simp [over, l, List.lookup_cons, beq_eq_false_iff_ne.2 ne]
      · rw [la]; simp [over, l]
    · cases hl
  · -- a jump
    cases hl
    refine ⟨Can.valid fetch rfl ⟨.all, .all, _, _, rfl⟩, fun r z hz => ?_⟩
    obtain ⟨u, c, hc⟩ := took fetch rfl hz
    cases hc
    exact ⟨rfl, F, ⟨rfl, hs.mt, hs.kn, trivial⟩, ag, fun _ _ => rfl, fun _ => trivial⟩
  · -- a guarded jump
    rename_i r j
    split at hl
    · rename_i v hv
      cases hl
      have hr : (bank σ.D F).lookup r = some v := opd_bank ag hv
      have hg := hs.guard (e := env k d t) hr
      by_cases h0 : v = 0
      · subst h0
        obtain ⟨can, after⟩ := Flow.skip fetch hg
        refine ⟨⟨_, _, can⟩, fun r z hz => ?_⟩
        obtain ⟨rfl, rfl⟩ := after r z hz
        exact ⟨rfl, F, hs.next, ag, fun _ _ => rfl, fun _ => trivial⟩
      · have hg : Guard.eval (env k d t) s (some (r, true)) = some true := by rw [hg]; simp [h0]
        refine ⟨Can.valid fetch hg ⟨.all, .all, _, _, rfl⟩, fun r z hz => ?_⟩
        obtain ⟨u, c, hc⟩ := took fetch hg hz
        cases hc
        exact ⟨rfl, F, ⟨by simp [h0], hs.mt, hs.kn, trivial⟩, ag, fun _ _ => rfl, fun _ => trivial⟩
    · cases hl
  · cases hl

/-! ## A stretch -/

/-- A line writes nothing that the stretch has used, and what an equation speaks of is used from then on. -/
theorem uses {dr : Bool} {l : Flow.Line} (hl : σ.silent dr l = some σ') :
    (∀ x, σ.R.testBit x = true → σ'.R.testBit x = true ∧ x ∉ lineOut l.2) ∧
    (dr = false → ∀ x ∈ lineOut l.2 ++ lineIn l.2, σ'.R.testBit x = true) := by
  have mono {is : List Nat} {x : Nat} (h : σ.R.testBit x = true) : (bits1 is σ.R).testBit x = true := bits1_bit.2 (.inl h)
  have mem {is : List Nat} {x : Nat} (h : x ∈ is) : (bits1 is σ.R).testBit x = true := bits1_bit.2 (.inr h)
  have ne {x y : Nat} (h : σ.R.testBit x = true) (h' : σ.R.testBit y = false) : x ≠ y := by rintro rfl; rw [h] at h'; cases h'
  unfold silent at hl
  simp only [bit_eq] at hl
  split at hl
  · split at hl
    · rename_i hk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
      have off : ∀ y, σ.R.testBit y = true → y ∉ [_] := fun y hy hm => ne hy hk.2 (List.mem_singleton.1 hm)
      split at hl
      · split at hl
        · cases hl
        split at hl
        · next hd => cases hl; exact ⟨fun x hx => ⟨hx, off x hx⟩, fun h => by rw [hd] at h; cases h⟩
        · split at hl
          · cases hl
          · cases hl; exact ⟨fun x hx => ⟨mono hx, off x hx⟩, fun _ x hx => mem hx⟩
      · split at hl
        · cases hl
        · cases hl; exact ⟨fun x hx => ⟨mono hx, off x hx⟩, fun _ x hx => mem hx⟩
    · cases hl
  · split at hl
    · rename_i hk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
      cases hl
      exact ⟨fun x hx => ⟨mono hx, fun hm => ne hx hk.1.2 (List.mem_singleton.1 hm)⟩, fun _ x hx => mem hx⟩
    · cases hl
  · split at hl
    · rename_i hk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
      cases hl
      refine ⟨fun x hx => ⟨mono hx, fun hm => ?_⟩, fun _ x hx => mem hx⟩
      rcases List.mem_cons.1 hm with e | hm
      · exact ne hx hk.1.1.1.2 e
      · exact ne hx hk.1.1.2 (List.mem_singleton.1 hm)
    · cases hl
  · cases hl; exact ⟨fun x hx => ⟨hx, List.not_mem_nil⟩, fun _ x hx => (List.not_mem_nil hx).elim⟩
  · split at hl
    · cases hl; exact ⟨fun x hx => ⟨hx, List.not_mem_nil⟩, fun _ x hx => (List.not_mem_nil hx).elim⟩
    · cases hl
  · cases hl

theorem run_cons {drop ps : List Nat} {p : Nat} (hr : σ.run drop (p :: ps) = some σ') :
    σ.pc = p ∧ Nat.blt p Site.length = true ∧ ∃ σ1, σ.silent (drop.contains p) (line p) = some σ1 ∧ σ1.run drop ps = some σ' := by
  unfold run at hr
  split at hr
  · rename_i hp
    simp only [Bool.and_eq_true, Nat.beq_eq] at hp
    split at hr
    · next σ1 h1 => exact ⟨hp.1, hp.2, σ1, h1, hr⟩
    · cases hr
  · cases hr

/-- What a line's equation speaks of stays as it is until the stretch ends. -/
theorem stays {drop : List Nat} : ∀ {ps : List Nat} {σ : Ctl}, σ.run drop ps = some σ' → ∀ {x : Nat}, σ.R.testBit x = true → ∀ p ∈ ps, x ∉ out p
  | [], _, _, _, _, _, hp => (List.not_mem_nil hp).elim
  | p :: ps, σ, hr, x, hx, y, hy => by
    obtain ⟨-, -, σ1, h1, h2⟩ := run_cons hr
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ((uses h1).1 x hx).2
    · exact stays h2 ((uses h1).1 x hx).1 y hy

/-- **A stretch**: its last line takes the node, with the file it leaves. -/
theorem run_ok (h : Setup k d) {drop : List Nat} {K : (Nat → Nat) → Tree} {G : Nat → Nat} {all : List Nat} :
    ∀ {ps : List Nat} {σ : Ctl} {F : Nat → Nat} {s : State}, ps ≠ [] → σ.run drop ps = some σ' → σ.Agree F →
      At (fun _ => True) s σ.pc m (bank σ.D F) →
      (∀ F', Post drop ps F F' → Post drop all G F') →
      (∀ F', (∀ r, (∀ p ∈ all, r ∉ out p) → F' r = G r) → σ'.Agree F' → Walk (env k d t) n σ'.pc m (bank σ'.D F') (K F')) →
      Tree.Follows (env k d t) (n + ps.length) s (Tree.run all drop G K)
  | [], _, _, _, hne, _, _, _, _, _ => (hne rfl).elim
  | p :: ps, σ, F, s, _, hr, ag, hs, post, cont => by
    obtain ⟨rfl, hp, σ1, h1, h2⟩ := run_cons hr
    obtain ⟨can, did⟩ := line_ok h hp h1 ag hs
    refine .inr (.inr ⟨can, fun r z hz _ => .inl ?_⟩)
    obtain ⟨rfl, F1, hz, ag1, off, eqn⟩ := did r z hz
    have post1 : ∀ F', Post drop ps F1 F' → Post drop all G F' := fun F' hF => post F' ⟨fun q hq hn => by
      rcases List.mem_cons.1 hq with rfl | hq
      · have hf : drop.contains σ.pc = false := by simpa using hn
        refine eqAt_congr (F := F1) (fun r hr => hF.2 r (stays h2 ((uses h1).2 hf r hr))) (eqn hf)
      · exact hF.1 q hq hn, fun r hr => (hF.2 r fun q hq => hr q (.tail _ hq)).trans (off r (hr _ (.head _)))⟩
    cases ps with
    | nil =>
      cases h2
      have hp1 := post1 F1 ⟨fun _ hq => (List.not_mem_nil hq).elim, fun _ _ => rfl⟩
      refine ⟨some ⟨m, _, .all, ⟨F1, fun _ _ _ => none⟩, ⟨[], []⟩⟩, K F1, ⟨_, _, rfl, ⟨hs.mt.symm, rfl, rfl, rfl, hp1⟩, ⟨rfl, trivial⟩, ?_, rfl⟩, cont F1 hp1.2 ag1 z hz⟩
      rw [hz.mt, hs.mt]; rfl
    | cons p' ps =>
      refine ⟨none, _, ⟨rfl, by rw [hz.mt, hs.mt], rfl⟩, ?_⟩
      exact run_ok h (List.cons_ne_nil _ _) h2 ag1 hz post1 cont

theorem run_ok' (h : Setup k d) {drop ps : List Nat} {K : (Nat → Nat) → Tree} {F : Nat → Nat} {s : State} (hne : ps ≠ [])
    (hr : σ.run drop ps = some σ') (ag : σ.Agree F) (hs : At (fun _ => True) s σ.pc m (bank σ.D F))
    (cont : ∀ F', (∀ r, (∀ p ∈ ps, r ∉ out p) → F' r = F r) → σ'.Agree F' → Walk (env k d t) n σ'.pc m (bank σ'.D F') (K F')) :
    Tree.Follows (env k d t) (n + ps.length) s (Tree.run ps drop F K) := by
  refine run_ok h hne hr ag hs (fun _ hF => hF) cont

/-! ## A line that makes a record -/

theorem passed {α : Type} {c : Bool} {x : Option α} {y : α} (h : (if c = true then x else none) = some y) : c = true ∧ x = some y := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem regs_iff : ∀ {as : List (Src Nat)} {rs : List Nat}, regs as = some rs → as = rs.map .reg
  | [], _, h => by cases h; rfl
  | .reg r :: as, _, h => by
    obtain ⟨rs, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [regs_iff hr]; rfl
  | .imm _ :: _, _, h | .shared _ :: _, _, h | .disp _ _ _ :: _, _, h => by cases h

theorem regs_bank {as : List (Src Nat)} {rs : List Nat} (h : regs as = some rs) (hh : σ.has rs = true) :
    Flow.vals 0 (bank σ.D F) as = some (rs.map F) ∧ as.length = rs.length := by
  rw [regs_iff h]
  refine ⟨(bank_vals fun r hr => ?_).trans ?_, List.length_map _⟩
  · obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    cases List.mem_singleton.1 hr
    exact has_iff.1 hh _ hx
  · rw [List.map_map]; rfl

theorem shared_elems (h : Setup k d) (t : Thread k) {w o n : Nat} (hs : sharedOk w o n = true) :
    (env k d t).elems (.sp .shared) w n (adr o) = some (cells t.1 w o n) := by
  simp only [sharedOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨pos, room⟩, al⟩, al'⟩ := hs
  rw [Env.elems, h.own t (.inl rfl) (by omega) al al']
  simp only [Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun i hi => mapM_all fun j hj => ?_
  rw [List.mem_range] at hi hj
  have : i * w + j < w * n := by
    calc i * w + j < i * w + w := by omega
      _ = (i + 1) * w := by ring
      _ ≤ n * w := Nat.mul_le_mul_right _ hi
      _ = w * n := Nat.mul_comm _ _
  rw [adr_add, adr_add]
  exact h.own t (.inl rfl) (by omega) (Nat.mod_one _) (Nat.mod_one _)

theorem zipIdx_keys (ds : List Nat) (f : Nat → Nat) : (ds.zipIdx.map fun r => (r.1, f r.2)).map Prod.fst = ds := by
  rw [List.map_map]; exact List.zipIdx_map_fst _ _

theorem put_eq (b : Regs) (ds : List Nat) (f : Nat → Nat) : put b ds f = (ds.zipIdx.map fun r => (r.1, f r.2)).reverse ++ b := by
  unfold put
  generalize ds.zipIdx = l
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih]; simp

theorem zip_keys {ds vs : List Nat} (h : ds.length ≤ vs.length) : (ds.zip vs).map Prod.fst = ds := List.map_fst_zip h

theorem tcBase {sh : TcShape} {addr off half row col n : Nat} (haddr : addr + off = tcAddr t row col)
    (hr : row + (if sh = .s32x32b then 32 else 16) ≤ 32)
    (hc : col + (if sh = .s32x32b then n else if sh = .s16x32bx2 then n + half else 2*n) ≤ 512) :
    tmemAt addr 0 off = tcAddr t row col := by
  unfold tmemAt tcAddr
  unfold tcAddr at haddr
  split_ifs at hr hc <;> omega

theorem syncWords_length {e : Env Nat Loc} {width : Nat} {cs : List Nat} {u : Told} {v : Pick} {ws : List Nat}
    (hw : syncWords e width cs u v = some ws) : (syncRegs ws).length = 4 := by
  obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.1 hw
  have hl : es.length = 4 := by
    unfold mmaSyncOuts at he
    simpa using (mapM_getElem? he).1
  match es, hl with
  | [_, _, _, _], _ => rfl

/-- **A checked line** takes its node of the tree. -/
theorem op_ok (h : Setup k d) {pc : Nat} {o : Op} {K : (Nat → Nat) → Tree} (e : σ.pc = pc) (hp : Nat.blt pc Site.length = true)
    (hc : σ.op (wp t) (ln t) o (line pc) = some σ') (ag : σ.Agree F)
    (cont : ∀ F', (∀ r, σ.D.testBit r = true → F' r = F r) → σ'.Agree F' → Walk (env k d t) n σ'.pc (m + o.meets) (bank σ'.D F') (K F')) :
    Walk (env k d t) (n + 1) pc m (bank σ.D F) (Tree.op (env k d t) t pc F K o) := by
  subst e
  have load {l : Regs} {ds : List Nat} {m' : Nat} (hσ : σ.next ds = σ') (hl : l.map Prod.fst = ds) (hf : σ.fresh ds = true)
      (hm : m' = m + o.meets) : Walk (env k d t) n (σ.pc + 1) m' (l.reverse ++ bank σ.D F) (K (over F l)) := by
    subst hσ hm
    refine Walk.over hl (cont _ (fun r hr => over_off fun hm => ?_) (ag.next hl hf))
    rw [hl] at hm
    rw [fresh_iff.1 hf r hm] at hr
    cases hr
  have same {m' : Nat} (hσ : σ.next [] = σ') (hm : m' = m + o.meets) : Walk (env k d t) n (σ.pc + 1) m' (bank σ.D F) (K F) := by
    subst hσ hm; exact cont _ (fun _ _ => rfl) ag
  generalize hi : line σ.pc = i at hc
  unfold op at hc
  split at hc
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hs⟩, hf⟩ := hk
    refine Walk.load h hp hi (opd_bank ag ha) (shared_elems h t hs) fun u v _ => ?_
    rw [put_eq]
    exact load (Option.some.inj hd) (zipIdx_keys _ _) hf rfl
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨rfl, hr⟩, ha⟩, hs⟩, hh⟩ := hk
    obtain ⟨hv, hn⟩ := regs_bank (F := F) hr hh
    exact Walk.store h hp hi (opd_bank ag ha) hv (by rw [hn]; exact shared_elems h t hs) (same (Option.some.inj hd) rfl)
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hw⟩, hu⟩, hx⟩, hf⟩ := hk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hu
    split at hx
    · rename_i v hv
      exact Walk.wait h hp hi (opd_bank ag ha) (opd_bank ag hv) (by rw [opd_bank ag hu]; rfl) hw (beq_iff_eq.1 hx)
        (load (l := [(_, 1)]) (Option.some.inj hd) rfl hf rfl)
    · cases hx
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨rfl, hsp⟩, ha⟩, h1⟩, hw⟩, hf⟩, hx⟩ := hk
    split at hx
    · rename_i v hv
      refine Walk.arrive h hp hi hsp (opd_bank ag ha) (opd_bank ag h1) (opd_bank ag hv) hw (of_decide_eq_true hx) fun v => ?_
      cases hd
      refine fun s hs => cont F (fun _ _ => rfl) ag s (at_file hs fun r hr => ?_)
      rw [List.lookup_cons]
      split
      · next e =>
        rw [beq_iff_eq.1 e, fresh_iff.1 hf _ (.head _)] at hr
        cases hr
      · exact bank_reg hr
    · cases hx
  · split at hc
    · next e => cases e; exact Walk.fence h hp hi (same (Option.some.inj hc) rfl)
    · cases hc
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact Walk.bar h hp hi (same (Option.some.inj hd) rfl)
  · split at hc
    · next e => cases e; exact Walk.barWarp h hp hi (same (Option.some.inj hc) rfl)
    · cases hc
  · split at hc
    · next e => cases e; exact Walk.tcWait h hp hi (same (Option.some.inj hc) rfl)
    · cases hc
  · exact Walk.regs h hp hi (same (Option.some.inj hc) rfl)
  · exact Walk.relinquish h hp hi (same (Option.some.inj hc) rfl)
  · obtain ⟨hk, hd⟩ := passed hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact Walk.alloc h hp hi (opd_bank ag hk.1) (opd_bank ag hk.2) (same (Option.some.inj hd) rfl)
  · obtain ⟨hk, hd⟩ := passed hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact Walk.dealloc h hp hi (opd_bank ag hk.1) (opd_bank ag hk.2) (same (Option.some.inj hd) rfl)
  · rename_i sh' half row col ds' sh ds a off half'
    obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, tcOk, Option.any_eq_true] at hk
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, v0, ha, hv⟩, ⟨h1, h2⟩, h3⟩, hf⟩ := hk
    have cells := tcCells (d := d) (t := t) hv h1 h2 h3
    have len (u : Told) (v : Pick) : ds.length ≤ (tcValues (tcSpan t sh ds.length half' row col).length u v).length := by simp [tcValues, tcSpan]
    have el : (tcSpan t sh ds.length half' row col).length = ds.length := by simp [tcSpan]
    have run := Walk.tcLd h (check := fun _ _ => True) (next := fun u v => K (over F (ds.zip (tcValues (tcSpan t sh ds.length half' row col).length u v)))) hp hi (opd_bank ag ha) cells
      fun u v _ => load (Option.some.inj hd) (zip_keys (len u v)) hf rfl
    simp only [el] at run
    rw [tcBase hv h1 h2] at run
    exact run
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, tcOk, Option.any_eq_true] at hk
    obtain ⟨⟨⟨⟨⟨rfl, hr⟩, rfl⟩, a, ha, hv⟩, ⟨h1, h2⟩, h3⟩, hh⟩ := hk
    obtain ⟨hv', hl⟩ := regs_bank (F := F) hr hh
    have cells := tcCells (d := d) (t := t) hv h1 h2 h3
    rw [← hl] at cells
    have run := Walk.tcSt h hp hi (opd_bank ag ha) hv' cells (same (Option.some.inj hd) rfl)
    rw [tcBase hv h1 h2, hl] at run
    exact run
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hk
    obtain ⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hn⟩, hf⟩ := hk
    exact Walk.ldmatrix h hp hi (opd_bank ag ha) hn fun u v _ => load (Option.some.inj hd) (zipIdx_keys _ _) hf rfl
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hk
    obtain ⟨⟨⟨⟨rfl, hr⟩, ha⟩, hn⟩, hh⟩ := hk
    obtain ⟨hv, hl⟩ := regs_bank (F := F) hr hh
    have := Walk.stmatrix h hp hi (opd_bank ag ha) hv (hl ▸ hn) (same (Option.some.inj hd) rfl)
    rw [hl] at this
    exact this
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hab⟩, hcs⟩, hw⟩, l1⟩, l2⟩, l3⟩, l4⟩, h1⟩, h2⟩, hf⟩ := hk
    obtain ⟨v1, -⟩ := regs_bank (F := F) hab h1
    obtain ⟨v2, e2⟩ := regs_bank (F := F) hcs h2
    refine Walk.mmaSync h hp hi hw ⟨l1, l2, l3, e2.trans l4⟩ v1 v2 fun u v ws hws _ => ?_
    rw [hws]
    exact load (Option.some.inj hd) (zip_keys (by rw [l1]; exact (syncWords_length hws).ge)) hf rfl
  · obtain ⟨hk, hd⟩ := passed hc
    clear hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.blt_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩, hl⟩, rfl⟩, h1⟩, hf⟩ := hk
    refine Walk.exchange h hp hi (bank_reg (has_iff.1 h1 _ (.head _))) hs fun u v o ho => ?_
    rw [ho]
    exact load (l := [(_, o.arg), (_, 1)]) (Option.some.inj hd) rfl hf rfl
  · cases hc

theorem run_off {drop : List Nat} {r : Nat} : ∀ {ps : List Nat} {σ : Ctl}, σ.run drop ps = some σ' → σ.D.testBit r = true →
    r ∉ (ps.filter (again drop)).flatMap out → σ'.D.testBit r = true ∧ ∀ p ∈ ps, r ∉ out p
  | [], _, h, hr, _ => by cases h; exact ⟨hr, fun _ hp => (List.not_mem_nil hp).elim⟩
  | p :: ps, σ, h, hr, hn => by
    obtain ⟨rfl, hp, σ1, h1, h2⟩ := run_cons h
    have one : σ1.D.testBit r = true ∧ (again drop σ.pc = false → r ∉ out σ.pc) := by
      clear h2 h hn
      unfold out again
      generalize line σ.pc = l at h1
      have ne {x y : Nat} (h : σ.D.testBit x = true) (h' : σ.D.testBit y = false) : x ≠ y := by rintro rfl; rw [h] at h'; cases h'
      have mono {is : List Nat} : (bits1 is σ.D).testBit r = true := bits1_bit.2 (.inl hr)
      unfold silent at h1
      simp only [bit_eq] at h1
      split at h1
      · obtain ⟨-, h1⟩ := passed h1
        split at h1
        · split at h1
          · cases h1
          split at h1
          · next hd => cases h1; exact ⟨bit_or.2 (.inl hr), fun h => by rw [hd] at h; cases h⟩
          · split at h1
            · cases h1
            · next hd => cases h1; exact ⟨mono, fun _ hm => ne hr (by simpa using hd) (List.mem_singleton.1 hm)⟩
        · split at h1
          · cases h1
          · next hd =>
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hd
            cases h1; exact ⟨mono, fun _ hm => ne hr hd.2 (List.mem_singleton.1 hm)⟩
      · obtain ⟨hk, h1⟩ := passed h1
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
        cases h1
        exact ⟨mono, fun h => by simp at h⟩
      · obtain ⟨hk, h1⟩ := passed h1
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
        cases h1
        refine ⟨mono, fun _ hm => ?_⟩
        rcases List.mem_cons.1 hm with e | hm
        · exact ne hr hk.1.1.1.1.1.2 e
        · exact ne hr hk.1.1.1.1.2 (List.mem_singleton.1 hm)
      · cases h1; exact ⟨hr, fun _ => List.not_mem_nil⟩
      · split at h1
        · cases h1; exact ⟨hr, fun _ => List.not_mem_nil⟩
        · cases h1
      · cases h1
    have hn' : r ∉ (ps.filter (again drop)).flatMap out := fun hm => hn (by
      obtain ⟨p, hp, hm⟩ := List.mem_flatMap.1 hm
      refine List.mem_flatMap.2 ⟨p, ?_, hm⟩
      rw [List.mem_filter] at hp ⊢
      exact ⟨.tail _ hp.1, hp.2⟩)
    obtain ⟨h3, h4⟩ := run_off h2 one.1 hn'
    refine ⟨h3, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · by_cases hd : again drop σ.pc = true
      · exact fun hm => hn (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨.head _, hd⟩, hm⟩)
      · exact one.2 (by simpa using hd)
    · exact h4 q hq

/-- A line that makes a record sets registers not written before. -/
theorem op_off {w l : Nat} {o : Op} {i : Flow.Line} {r : Nat} (hc : σ.op w l o i = some σ') (hr : σ.D.testBit r = true) :
    σ'.D.testBit r = true := by
  have mono {is : List Nat} : (bits1 is σ.D).testBit r = true := bits1_bit.2 (.inl hr)
  unfold op at hc
  split at hc <;> first
    | (obtain ⟨-, hd⟩ := passed hc; cases hd; first | exact mono | exact hr)
    | (split at hc <;> cases hc; exact hr)
    | (cases hc <;> first | exact mono | exact hr)

/-- **A checked list of actions is a walk.** The registers written before keep their numbers, but those it advances. -/
theorem acts_ok (h : Setup k d) {K : (Nat → Nat) → Tree} : ∀ {as : List Code} {σ : Ctl} {m : Nat} {F : Nat → Nat},
    σ.acts (wp t) (ln t) as = some σ' → σ.Agree F →
    (∀ F', σ'.Agree F' → (∀ r, σ.D.testBit r = true → r ∉ moved as → σ'.D.testBit r = true ∧ F' r = F r) →
      Walk (env k d t) n σ'.pc (m + meets as) (bank σ'.D F') (K F')) →
    Walk (env k d t) (n + cost as) σ.pc m (bank σ.D F) (Tree.acts (env k d t) t as F K)
  | [], σ, m, F, hc, ag, cont => by cases hc; exact cont F ag fun _ hr _ => ⟨hr, rfl⟩
  | a :: as, σ, m, F, hc, ag, cont => by
    unfold acts at hc
    split at hc
    · rename_i σ1 h1
      have ec : cost (a :: as) = a.cost + cost as := List.sum_cons
      have em : meets (a :: as) = a.meets + meets as := List.sum_cons
      have ed : moved (a :: as) = a.moved ++ moved as := List.flatMap_cons
      rw [em] at cont
      simp only [ed, List.mem_append, not_or] at cont
      cases a with
      | run ps drop =>
        obtain ⟨hne, h1⟩ := passed h1
        intro s hs
        rw [ec, show n + (Code.cost (.run ps drop) + cost as) = n + cost as + ps.length by simp only [Code.cost]; omega]
        refine run_ok' h (by simpa using hne) h1 (σ := { σ with R := 0 }) ag hs fun F' off ag' => ?_
        refine acts_ok h hc ag' fun F'' ag'' off' => ?_
        have := cont F'' ag'' fun r hr hn => by
          obtain ⟨h2, h3⟩ := run_off h1 (σ := { σ with R := 0 }) hr hn.1
          obtain ⟨h4, h5⟩ := off' r h2 hn.2
          exact ⟨h4, h5.trans (off r h3)⟩
        simpa [Code.meets] using this
      | op pc o =>
        obtain ⟨hk, h1⟩ := passed h1
        simp only [Bool.and_eq_true, Nat.beq_eq] at hk
        rw [hk.1, ec, show n + (Code.cost (.op pc o) + cost as) = n + cost as + 1 by simp only [Code.cost]; omega]
        refine op_ok h hk.1 hk.2 h1 ag fun F' off ag' => ?_
        refine acts_ok h hc ag' fun F'' ag'' off' => ?_
        have := cont F'' ag'' fun r hr hn => by
          obtain ⟨h4, h5⟩ := off' r (op_off h1 hr) hn.2
          exact ⟨h4, h5.trans (off r hr)⟩
        simpa [Code.meets, Nat.add_assoc] using this
    · cases hc

end Ctl

/-- Some of a bank's registers, by name. -/
theorem Walk.forget {b b' : Regs} (cont : Walk (env k d t) n pc m b' q) (hb : ∀ r v, b'.lookup r = some v → b.lookup r = some v) :
    Walk (env k d t) n pc m b q := fun s hs => cont s ⟨hs.pc, hs.mt, fun r v hr => hs.kn (hb r v hr), trivial⟩

/-- **A checked block**, between two banks of known numbers and over registers `free` that it leaves alone. -/
theorem Walk.block (h : Setup k d) {pc' : Nat} {fin fin' free : Regs} {as : List Code}
    (hc : blockOk (wp t) (ln t) pc pc' fin fin' (keys free) as = true)
    (cont : Walk (env k d t) n pc' (m + meets as) (fin' ++ free) q) :
    Walk (env k d t) (n + cost as) pc m (fin ++ free) (Tree.acts (env k d t) t as (fileOf (fin ++ free)) fun _ => q) := by
  unfold blockOk at hc
  split at hc
  · rename_i σ' hσ
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hc
    obtain ⟨⟨⟨rfl, h1⟩, small⟩, h2⟩ := hc
    have small : (fin.all fun x => Nat.blt x.2 (2 ^ 64)) = true := List.all_eq_true.2 small
    have look {b : Regs} {r : Nat} (hr : r ∈ keys b) : ∃ v, b.lookup r = some v := by
      obtain ⟨v, hv⟩ := lookup_rev (l := b.reverse) (r := r) (by simpa [keys] using hr)
      exact ⟨v, by simpa using hv⟩
    have key {b : Regs} {r v : Nat} (hr : b.lookup r = some v) : (r, v) ∈ b := by
      obtain ⟨a, c, e, -⟩ := List.lookup_eq_some_iff.1 hr
      rw [e]; simp
    let σ : Ctl := { pc := pc, B := pack fin, C := bits1 (keys fin) 0, D := bits1 (keys fin ++ keys free) 0 }
    have held {r : Nat} : σ.D.testBit r = true ↔ r ∈ keys fin ∨ r ∈ keys free := by
      change (bits1 _ 0).testBit r = true ↔ _
      rw [bits1_bit, List.mem_append]; simp
    refine Walk.file (D := σ.D) (F := fileOf (fin ++ free)) ?_ fun r hr => ?_
    · refine Ctl.acts_ok h (σ := σ) hσ (fun r hr => ?_) fun F' ag off => Walk.forget cont fun r v hv => ?_
      · have hr : r ∈ keys fin := by simpa [σ, bits1_bit] using hr
        obtain ⟨v, hv⟩ := look hr
        refine ⟨held.2 (.inl hr), ?_⟩
        change _ = slot (pack fin) r
        rw [slot_pack small hv]
        simp [fileOf, List.lookup_append, hv]
      · rw [List.lookup_append] at hv
        cases e : fin'.lookup r with
        | some u =>
          rw [e] at hv
          cases hv
          obtain ⟨h3, h4⟩ := h1 _ (key e)
          rw [bit_eq] at h3
          obtain ⟨h5, h6⟩ := ag r h3
          rw [bank_reg h5, h6]; exact congrArg some h4
        | none =>
          rw [e, Option.none_or] at hv
          have hr : r ∈ keys free := List.mem_map.2 ⟨_, key hv, rfl⟩
          obtain ⟨h3, h4⟩ := h2 r hr
          obtain ⟨h5, h6⟩ := off r (held.2 (.inr hr)) h3
          have none : fin.lookup r = none := by
            cases e : fin.lookup r with
            | none => rfl
            | some u => exact (h4 (List.mem_map.2 ⟨_, key e, rfl⟩)).elim
          rw [bank_reg h5, h6]
          simp [fileOf, List.lookup_append, none, hv]
    · obtain ⟨v, hv⟩ := look (b := fin ++ free) (r := r) (by simpa [keys] using held.1 hr)
      rw [fileOf, hv]; rfl
  · cases hc

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.block
