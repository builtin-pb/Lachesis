import Kernels.GemmFp4.Ring.Source

/-!
# An mbarrier whose arrivals are not known

Of the word we know only that every write after its setting up is an update of an mbarrier: not whose, nor how often. That already bounds its phase by the arrivals before a read (`Loose.count`), and lets no thread see the phase fall (`Loose.mono`). Both go along the chain of sources; an update that is undefined on what it reads leaves the value.
-/

namespace Lachesis.GemmFp4.Ring

open Exec

/-- Execution precedence is well founded among the finitely many non-initial events. -/
theorem before_induction {I : Ids} [I.One] {E : Type} {G : Exec I E}
    (ha : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e})
    {P : E → Prop} (step : ∀ x, (∀ y, G.Before y x → ¬G.IsInit y → P y) → P x) (e : E) : P e := by
  classical
  let A := finite.toFinset
  let prior := fun e => A.filter (G.Before · e)
  refine (measure fun x => (prior x).card).wf.induction e ?_
  intro x ih
  apply step
  intro y hy hni
  apply ih
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_,fun sub => ?_⟩
  · obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hm,hb.trans hy⟩
  · have hm : y ∈ A := finite.mem_toFinset.mpr hni
    exact ha.time.1 y (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hm,hy⟩))).2

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E} {a b r r' s z : E} {c : Nat}

/-- The steps of one word's history from `a` to `b`. -/
def Chain (G : Exec I E) : E → E → Prop := Relation.TransGen (Plan.Link G)

def arrivals (G : Exec I E) (a : E) : Nat := match G.upd? a with
  | some (.mb n _) => n
  | _ => 0

abbrev MbUpdate (G : Exec I E) (z a : E) : Prop :=
  ¬G.IsInit a ∧ G.Reads a ∧ G.SameFp a z ∧ G.obj a ∧
    ∃ n x, G.upd? a = some (.mb n x) ∧ G.wv a = ((Upd.mb n x).eval (G.rv a)).getD (G.rv a)

structure Loose (G : Exec I E) (z : E) (c : Nat) : Prop where
  byte : ∃ l, G.In z l
  writes : G.Writes z
  fresh : ¬G.Reads z
  value : G.wv z = .mbar ⟨c, 0, c, 0⟩
  pos : 0 < c
  cover : ∀ a, G.Writes a → G.Overlap a z → (G.IsInit a ∧ ¬G.IsInit z) ∨ a = z ∨ MbUpdate G z a
  first : ∀ b, G.obj b → G.SameFp b z → ¬G.IsInit b → G.IsInit z ∨ G.Cause z b

namespace Loose

omit [I.One] in
theorem _root_.Lachesis.GemmFp4.Ring.MbUpdate.reading (ha : MbUpdate G z a) : Plan.Reading G z a :=
  ⟨ha.2.1, ha.1, ha.2.2.2.1, ha.2.2.1⟩

omit [I.One] in
theorem _root_.Lachesis.GemmFp4.Ring.MbUpdate.writes (ha : MbUpdate G z a) : G.Writes a := by
  obtain ⟨-, -, -, -, n, x, hu, -⟩ := ha
  unfold upd? at hu
  split at hu <;> simp at hu
  rename_i hacc
  unfold Writes
  split <;> simp_all [Op.writes]

omit [I.One] in
/-- One update: the phase does not fall, and the arrivals of the completed phases and of this one grow by at most its own. -/
theorem _root_.Lachesis.GemmFp4.Ring.MbUpdate.step (ha : MbUpdate G z a) {s : MbState} (hs : G.rv a = .mbar s) :
    ∃ t, G.wv a = .mbar t ∧ t.count = s.count ∧ s.phase ≤ t.phase ∧ (s.pending ≤ s.count → t.pending ≤ t.count ∧
      t.phase * s.count + (s.count - t.pending) ≤ arrivals G a + (s.phase * s.count + (s.count - s.pending))) := by
  obtain ⟨-, -, -, -, n, x, hu, hv⟩ := ha
  rw [hs] at hv
  simp only [arrivals, hu]
  simp only [Upd.eval, Upd.mbStep] at hv
  split at hv
  · refine ⟨_, hv, ?_⟩
    simp only [MbState.step]
    split
    · rename_i hd hz
      have := hd.1
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
      refine ⟨rfl, Nat.le_succ _, fun hp => ⟨le_rfl, ?_⟩⟩
      rw [Nat.succ_mul]; dsimp only; omega
    · exact ⟨rfl, le_rfl, fun hp => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  · exact ⟨s, hv, rfl, le_rfl, fun hp => ⟨hp, by omega⟩⟩

omit [I.One] in
theorem kind (L : Loose G z c) (h : G.Admitted) (hr : Plan.Reading G z r) {l : I.Loc} (hrf : G.rf s l r) :
    s = z ∨ MbUpdate G z s := by
  obtain ⟨hs, -, hsl, hrl⟩ := h.wf.rf_wf s l r hrf
  have hl := (hr.fp l).mp hrl
  exact (L.cover s hs ⟨l, hsl, hl⟩).resolve_left fun ⟨hi, hz⟩ =>
    h.no_read_init hrf hi L.writes hl hz (fun e => L.fresh (e ▸ hr.reads)) ((L.first _ hr.object hr.fp hr.ni).resolve_left hz)

omit [I.One] in
theorem init_co (L : Loose G z c) (h : G.Admitted) (ha : MbUpdate G z a) (hw : G.Writes a) : G.co z a := by
  obtain ⟨l, hl⟩ := L.byte
  have hov : G.Overlap z a := ⟨l, hl, (ha.2.2.1 l).mpr hl⟩
  have hne : z ≠ a := fun e => L.fresh (e ▸ ha.2.1)
  exact (L.first a ha.2.2.2.1 ha.2.2.1 ha.1).elim (h.wf.co_init z a · hw hov hne) (h.co_of_cause L.writes hw hov hne)

theorem obj (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) (hr : Plan.Reading G z r) :
    ∃ s, G.rv r = .mbar s ∧ s.count = c := by
  induction r using before_induction h finite
  rename_i r ih
  have src {w l} (hrf : G.rf w l r) : ∃ s, G.wv w = .mbar s ∧ s.count = c := by
    rcases L.kind h hr hrf with rfl | hw
    · exact ⟨_, L.value, rfl⟩
    · obtain ⟨s, hs, hc⟩ := ih w (.single (.inr (.inr ⟨l, hrf⟩))) hw.1 hw.reading
      obtain ⟨t, ht, hc', -⟩ := hw.step hs
      exact ⟨t, ht, hc'.trans hc⟩
  rcases h.wf.rv_wf r hr.reads with ⟨-, w, l, hrf, hv⟩ | ⟨-, hn⟩
  · exact hv ▸ src hrf
  · obtain ⟨l, hl⟩ := L.byte
    obtain ⟨w, hrf⟩ := h.wf.rf_total r l hr.reads ((hr.fp l).mpr hl)
    obtain ⟨s, hs, -⟩ := src hrf
    simpa [hs, Val.obj] using (hn w l hrf).1

/-- The value read is one source's, even if the bytes had several. -/
theorem source (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) (hr : Plan.Reading G z r) :
    ∃ s l, G.rf s l r ∧ G.rv r = G.wv s ∧ (s = z ∨ MbUpdate G z s) := by
  obtain ⟨_, hv, -⟩ := L.obj h finite hr
  rcases h.wf.rv_wf r hr.reads with ⟨-, w, l, hrf, hw⟩ | ⟨⟨n, hn, -⟩, -⟩
  · exact ⟨w, l, hrf, hw, L.kind h hr hrf⟩
  · simp [hv] at hn

/-- The word's history along the chain of sources up to a read: what holds of the first state and is kept by each update holds of the state read, with the updates on the way. -/
theorem along [DecidableEq E] {Q : MbState → Finset E → Prop} (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e})
    (zero : Q ⟨c, 0, c, 0⟩ ∅)
    (step : ∀ {a S s t}, MbUpdate G z a → a ∉ S → s.count = c → G.rv a = .mbar s → G.wv a = .mbar t → Q s S → Q t (insert a S))
    (hr : Plan.Reading G z r) :
    ∃ s S, G.rv r = .mbar s ∧ Q s S ∧ ∀ a ∈ S, MbUpdate G z a ∧ G.Before a r ∧ (G.obj r → Chain G a r) := by
  induction r using before_induction h finite
  rename_i r ih
  obtain ⟨w, l, hrf, hv, hk⟩ := L.source h finite hr
  rcases hk with rfl | hw
  · exact ⟨_, ∅, hv.trans L.value, zero, by simp⟩
  have hb : G.Before w r := .single (.inr (.inr ⟨l, hrf⟩))
  have at_ {v} (hv : MbUpdate G z v) (ho : G.obj r) : G.AtomicWith v r := .inr ⟨hv.2.2.2.1, ho, fun l => (hv.2.2.1 l).trans (hr.fp l).symm⟩
  have hl (ho : G.obj r) : Plan.Link G w r := ⟨h.readsFrom hrf (at_ hw ho) fun v l' hv => (L.kind h hr hv).elim
    (fun e => .inr (.inr (e ▸ L.init_co h hw (h.wf.rf_wf _ _ _ hrf).1))) fun hv => .inr (.inl (at_ hv ho)), at_ hw ho⟩
  obtain ⟨s, S, hs, hQ, hS⟩ := ih w hb hw.1 hw.reading
  obtain ⟨_, hs', hc⟩ := L.obj h finite hw.reading
  cases hs.symm.trans hs'
  obtain ⟨t, ht, -⟩ := hw.step hs
  refine ⟨t, insert w S, hv.trans ht, step hw (fun ha => h.noThinAir w (hS w ha).2.1) hc hs ht hQ, fun a ha => ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact ⟨hw, hb, fun ho => .single (hl ho)⟩
  · obtain ⟨hu, hb', hch⟩ := hS a ha
    exact ⟨hu, hb'.trans hb, fun ho => (hch hw.2.2.2.1).tail (hl ho)⟩

theorem count_chain (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) (hr : Plan.Reading G z r) :
    ∃ S : Finset E, (∀ a ∈ S, MbUpdate G z a ∧ G.Before a r ∧ (G.obj r → Chain G a r)) ∧
      (G.rv r).phase * c ≤ ∑ a ∈ S, arrivals G a := by
  classical
  obtain ⟨s, S, hs, ⟨-, hle⟩, hS⟩ := L.along h finite
    (Q := fun s S => s.pending ≤ c ∧ s.phase * c + (c - s.pending) ≤ ∑ a ∈ S, arrivals G a) (by simp)
    (fun ha hn hc hs ht ⟨hp, hle⟩ => by
      subst hc
      obtain ⟨t, ht', hc, -, hstep⟩ := ha.step hs
      cases ht.symm.trans ht'
      rw [Finset.sum_insert hn]
      have := hstep hp
      omega) hr
  exact ⟨S, hS, by rw [hs]; simp only [Val.phase]; omega⟩

theorem count (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) (hr : Plan.Reading G z r) :
    ∃ S : Finset E, (∀ a ∈ S, a ≠ z ∧ ¬G.IsInit a ∧ G.Writes a ∧ G.SameFp a z ∧ G.Before a r) ∧
      (G.rv r).phase * c ≤ ∑ a ∈ S, arrivals G a :=
  let ⟨S, hS, hle⟩ := L.count_chain h finite hr
  ⟨S, fun a ha => have hu := (hS a ha).1
    ⟨fun e => L.fresh (e ▸ hu.2.1), hu.1, hu.writes, hu.2.2.1, (hS a ha).2.1⟩, hle⟩

/-- What precedes an update in coherence is its source or precedes that. -/
theorem pred (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e})
    (ha : MbUpdate G z a) (hb : MbUpdate G z b) (hab : G.co a b) :
    ∃ w l, G.rf w l b ∧ G.rv b = G.wv w ∧ (a = w ∨ MbUpdate G z w ∧ G.co a w) := by
  obtain ⟨w, l, hrf, hv, hk⟩ := L.source h finite hb.reading
  obtain ⟨hww, -, hwl, hbl⟩ := h.wf.rf_wf _ _ _ hrf
  refine ⟨w, l, hrf, hv, or_iff_not_imp_left.mpr fun hne => ?_⟩
  have haw : G.co a w := (h.wf.co_total a w ha.writes hww ⟨l, (ha.2.2.1 l).mpr ((hb.2.2.1 l).mp hbl), hwl⟩ hne).resolve_right
    fun hwa => (h.rmw_source hrf hb.writes).2 a (.inr ⟨ha.2.2.2.1, hb.2.2.2.1, fun l => (ha.2.2.1 l).trans (hb.2.2.1 l).symm⟩) ⟨hwa, hab⟩
  exact ⟨hk.resolve_left fun e => h.co_cycle haw (e ▸ L.init_co h ha ha.writes), haw⟩

/-- Phases do not fall along coherence. -/
theorem co_phase (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e})
    (ha : MbUpdate G z a) (hb : MbUpdate G z b) (hab : G.co a b) : (G.wv a).phase ≤ (G.wv b).phase := by
  induction b using before_induction h finite
  rename_i b ih
  obtain ⟨w, l, hrf, hv, hk⟩ := L.pred h finite ha hb hab
  obtain ⟨s, hs, -⟩ := L.obj h finite hb.reading
  obtain ⟨t, ht, -, hle, -⟩ := hb.step hs
  have hwt : (G.wv w).phase ≤ (G.wv b).phase := by rw [← hv, hs, ht]; exact hle
  rcases hk with rfl | ⟨hw, haw⟩
  · exact hwt
  · exact (ih w (.single (.inr (.inr ⟨l, hrf⟩))) hw.1 hw haw).trans hwt

/-- A thread does not see the phase fall (coherence per location). -/
theorem mono (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e})
    (hr : Plan.Reading G z r) (hr' : Plan.Reading G z r')
    (hpo : G.po r r') (hn : ¬G.Writes r') : (G.rv r).phase ≤ (G.rv r').phase := by
  obtain ⟨s, l, hrf, hv, hk⟩ := L.source h finite hr
  obtain ⟨s', l', hrf', hv', hk'⟩ := L.source h finite hr'
  rw [hv, hv']
  obtain ⟨hws, -⟩ := h.wf.rf_wf _ _ _ hrf
  obtain ⟨hws', -, hsl', hrl'⟩ := h.wf.rf_wf _ _ _ hrf'
  rcases hk with rfl | hs
  · rw [L.value]; exact Nat.zero_le _
  by_cases hne : s = s'
  · rw [hne]
  have hsl := (hs.2.2.1 l').mpr ((hr'.fp l').mp hrl')
  have hco : G.co s s' := (h.wf.co_total s s' hws hws' ⟨l', hsl, hsl'⟩ hne).resolve_right fun hco => by
    have hsr : r' ≠ s := by rintro rfl; exact hn hws
    let S : Set E := {r, r', s}
    have rd (x : S) : G.obj x ∧ G.SameFp x z := by
      obtain ⟨x, rfl | rfl | rfl⟩ := x
      exacts [⟨hr.object, hr.fp⟩, ⟨hr'.object, hr'.fp⟩, ⟨hs.2.2.2.1, hs.2.2.1⟩]
    let e₁ : S := ⟨r, by simp [S]⟩
    let e₂ : S := ⟨r', by simp [S]⟩
    let e₃ : S := ⟨s, by simp [S]⟩
    have a : G.po (e₁ : E) e₂ ∨ G.Com (e₁ : E) e₂ := .inl hpo
    have b : G.po (e₂ : E) e₃ ∨ G.Com (e₂ : E) e₃ := .inr (.inr (.inr ⟨s', l', hrf', hsl, hsr, hco⟩))
    have c : G.po (e₃ : E) e₁ ∨ G.Com (e₃ : E) e₁ := .inr (.inl ⟨l, hrf⟩)
    exact h.scPerLoc S (fun a b => .inr ⟨(rd a).1, (rd b).1, fun l => ((rd a).2 l).trans ((rd b).2 l).symm⟩) e₁
      (.tail (.tail (.single a) b) c)
  rcases hk' with rfl | hs'
  · exact (h.co_cycle hco (L.init_co h hs hws)).elim
  · exact L.co_phase h finite hs hs' hco

end Loose

omit [I.One] in
theorem Plan.Word.loose {P : Plan W E} {w : W} (hw : P.Word G w z) (H : P.Rules G) (hn : (P.mode w).named = false) :
    ∃ c, Loose G z c := by
  have hv := H.valid w
  have value := hw.value
  have upd (p) : ∃ n x, (P.mode w).upd p = .mb n x := by
    cases hm : P.mode w <;> simp only [hm, Mode.named, Bool.true_eq_false] at hn
    simp only [Mode.upd]
    split <;> [skip; split] <;> exact ⟨_, _, rfl⟩
  cases hm : P.mode w <;> simp only [hm, Mode.named, Bool.true_eq_false] at hn
  rename_i c ps
  rw [hm] at hv value
  refine ⟨c, hw.byte, hw.writes, hw.fresh, by simpa [Mode.state, Mode.came, Mode.debt, Mode.brought] using value, hv.1,
    fun a ha hov => (hw.cover a ha hov).imp_right (Or.imp_right fun hA => ?_), hw.first⟩
  obtain ⟨m, p, ha⟩ := hA
  obtain ⟨n, x, hu⟩ := upd p
  have M := (H.update ha).modifies (Mode.upd_obj ..)
  exact ⟨M.ni, M.reads, hw.arr _ ⟨m, p, ha⟩, M.obj, n, x, hu ▸ M.update, hu ▸ M.value⟩

end Lachesis.GemmFp4.Ring
