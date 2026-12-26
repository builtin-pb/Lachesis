import Kernels.MegaMoe.Ring.Window

/-!
# A ring whose phases differ

`Ring/Plan` to `Ring/Window` for a word whose phases need not have the same copies: `Rota.mode w m` is the mode of phase `m`. All else is as there, and this should take its place: a plan is a rota whose modes are the same in every phase. -/

namespace Lachesis.Exec.Ring
open Plan (Reading Link)

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E}
/-- A plan of arrivals and waits, with a mode for each phase of a word. -/
structure Rota (W E : Type) where
  mode : W → Nat → Mode
  arr : W → Nat → Nat → E → Prop
  wait : W → Nat → E → Prop

namespace Rota

def Arr (P : Rota W E) (w : W) (a : E) : Prop := ∃ m p, P.arr w m p a

def Wait (P : Rota W E) (w : W) (q : E) : Prop := ∃ m, P.wait w m q

def Active (P : Rota W E) (w : W) : Prop := ∃ e, P.Arr w e ∨ P.Wait w e

/-- What a return establishes for every contributor, including unit signals; an arrival whose scope leaves the waiting thread out is counted, and tells nothing. -/
def Reached (P : Rota W E) (G : Exec I E) (w : W) (m : Nat) (q : E) : Prop :=
  ∀ j, j < m → ∀ p, p < (P.mode w j).slots → ∃ a, P.arr w j p a ∧ G.Before a q ∧ (G.MorallyStrong a q → G.Obs a q ∧ (G.rel a → G.acq q → G.Sync a q))

def Earlier (P : Rota W E) (G : Exec I E) (e : E) : Prop :=
  ∀ w m q, P.wait w m q → G.Before q e → P.Reached G w m q

/-- Initialization and isolation of one word. For named barriers `z` is
the launch's initial write, for mbarriers the result of `mbarrier.init`. -/
structure Word (P : Rota W E) (G : Exec I E) (w : W) (z : E) : Prop where
  byte : ∃ l, G.In z l
  writes : G.Writes z
  fresh : ¬G.Reads z
  value : G.wv z = (P.mode w 0).state 0 ∅
  cover : ∀ a, G.Writes a → G.Overlap a z → P.Earlier G a →
    (G.IsInit a ∧ ¬G.IsInit z) ∨ a = z ∨ P.Arr w a
  first : ∀ b, G.Reads b → (G.obj b ∨ G.blocks b) → G.SameFp b z → ¬G.IsInit b → G.IsInit z ∨ G.Cause z b
  arr : ∀ a, P.Arr w a → G.SameFp a z
  wait : ∀ q, P.Wait w q → G.SameFp q z
  atomic : ∀ a, P.Arr w a → ∀ b, G.Reads b → (G.obj b ∨ G.blocks b) → G.SameFp b z → ¬G.IsInit b → G.AtomicWith a b

/-- The test operand at a parity wait, or the earlier arrival of `bar.sync`
whose phase the wait tests. -/
def Test (P : Rota W E) (G : Exec I E) (w : W) (m : Nat) (q : E) : Prop :=
  ((P.mode w 0).named = false ∧ Acquire G q (.parity (m % 2 == 0))) ∨
  ((P.mode w 0).named = true ∧ ∃ j p a, m = j + 1 ∧ P.arr w j p a ∧ G.Cause a q ∧
    Acquire G q (.past (G.rv a).phase))

structure Rules (P : Rota W E) (G : Exec I E) : Prop where
  finite : Set.Finite {e | ¬G.IsInit e}
  valid : ∀ w m, (P.mode w m).Valid
  kind : ∀ w m, (P.mode w m).named = (P.mode w 0).named
  turn : ∀ w m, (P.mode w m).state (m + 1) ∅ = (P.mode w (m + 1)).state (m + 1) ∅
  word : ∀ w, P.Active w → ∃ z, P.Word G w z
  bounds : ∀ {w m p a}, P.arr w m p a → p < (P.mode w m).slots
  unique : ∀ {w m p a b}, P.arr w m p a → P.arr w m p b → a = b
  seat : ∀ {w m p j r a}, P.arr w m p a → P.arr w j r a → m = j ∧ p = r
  update : ∀ {w m p a}, P.arr w m p a → Update G a ((P.mode w m).upd p)
  test : ∀ {w m q}, P.wait w m q → P.Test G w m q
  reuse : ∀ {w m p a}, P.arr w (m+1) p a → P.Earlier G a → ∃ q, P.wait w (m+1) q ∧ G.Before q a
  floor : ∀ {w j q}, P.wait w (j+2) q → (P.mode w 0).named = false → ∃ r, P.wait w (j+1) r ∧ (G.po r q ∨ G.Before r q ∧ ∀ a, P.Arr w a → G.Before a r → (G.MorallyStrong a r → G.Obs a r ∧ (G.rel a → G.acq r → G.Sync a r)) → G.Cause a q)

end Rota

variable {a q : E} {c : Cond}

namespace Rota
variable {P : Rota W E} {w : W} {m p : Nat}
theorem Rules.modifies (H : P.Rules G) (h : P.Arr w a) :
    ∃ u, Modifies G a u := by
  obtain ⟨m,p,h⟩ := h
  exact ⟨_, (H.update h).modifies (Mode.upd_obj ..)⟩

theorem Rules.returns (H : P.Rules G) (ha : G.Admitted) (h : P.Wait w q) :
    ∃ c, Return G q c := by
  obtain ⟨m,h⟩ := h
  rcases H.test h with ⟨_,h⟩ | ⟨_,_,_,_,_,_,_,h⟩ <;> exact ⟨_, h.returns ha⟩

theorem Rules.arr_plain (H : P.Rules G) (h : P.arr w m p a) : G.tcgen05 a = false := (H.update h).plain

theorem Rules.wait_plain (H : P.Rules G) (ha : G.Admitted) (h : P.Wait w q) : G.tcgen05 q = false :=
  (H.returns ha h).choose_spec.plain

end Rota

namespace Rota
variable {P : Rota W E} {w : W} {a b q r s z : E} {m p j : Nat} {S : Finset Nat}

structure Source (P : Rota W E) (G : Exec I E) (w : W) (z r s : E) : Prop where
  kind : s = z ∨ P.Arr w s
  all : ∀ l, G.In r l → G.rf s l r

theorem Rules.write (H : P.Rules G) (h : P.Arr w a) : G.Writes a :=
  (H.modifies h).choose_spec.writes

theorem Rules.reading (H : P.Rules G) (hw : P.Word G w z) (h : P.Arr w a) :
    Reading G z a := by
  obtain ⟨_,hm⟩ := H.modifies h
  exact ⟨hm.reads, hm.ni, .inl hm.obj, hw.arr _ h⟩

theorem Rules.waiting (H : P.Rules G) (ha : G.Admitted)
    (hw : P.Word G w z) (h : P.Wait w q) : Reading G z q := by
  obtain ⟨_,hr⟩ := H.returns ha h
  exact ⟨hr.reads, hr.ni, .inr hr.blocks, hw.wait _ h⟩

namespace Word

theorem overlap (hw : P.Word G w z) (ha : P.Arr w a) (hb : P.Arr w b) : G.Overlap a b := by
  obtain ⟨l,hl⟩ := hw.byte
  exact ⟨l, (hw.arr a ha l).mpr hl, (hw.arr b hb l).mpr hl⟩

theorem init_co (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted) (ha : P.Arr w a) :
    G.co z a := by
  obtain ⟨l,hl⟩ := hw.byte
  have hr := H.reading hw ha
  have hov : G.Overlap z a := ⟨l, hl, (hr.fp l).mpr hl⟩
  have hne : z ≠ a := fun e => hw.fresh (e.symm ▸ hr.reads)
  rcases hw.first a hr.reads hr.object hr.fp hr.ni with hi | hc
  · exact h.wf.co_init z a hi (H.write ha) hov hne
  · exact h.co_of_cause hw.writes (H.write ha) hov hne hc

theorem source (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted)
    (hr : Reading G z r) (he : P.Earlier G r) : ∃ s, P.Source G w z r s := by
  classical
  have kind : ∀ s l, G.rf s l r → s = z ∨ P.Arr w s := by
    intro s l hrf
    obtain ⟨hs,-,hsl,hrl⟩ := h.wf.rf_wf s l r hrf
    have hl := (hr.fp l).mp hrl
    apply (hw.cover s hs ⟨l,hsl,hl⟩ fun v m q hq hb => he v m q hq (hb.tail (.inr (.inr ⟨l,hrf⟩)))).resolve_left
    rintro ⟨hi,hz⟩
    exact h.no_read_init hrf hi hw.writes hl hz (fun e => hw.fresh (e.symm ▸ hr.reads))
      ((hw.first _ hr.reads hr.object hr.fp hr.ni).resolve_left hz)
  by_cases hall : ∀ l, G.In r l → G.rf z l r
  · exact ⟨z, .inl rfl, hall⟩
  push Not at hall
  obtain ⟨l,hl,hn⟩ := hall
  obtain ⟨s,hs⟩ := h.wf.rf_total r l hr.reads hl
  have hsa := (kind s l hs).resolve_left (fun e => hn (e ▸ hs))
  have atom : ∀ a, P.Arr w a → G.AtomicWith r a := fun a h' =>
    (hw.atomic a h' r hr.reads hr.object hr.fp hr.ni).symm
  refine ⟨s, .inr hsa, fun l' hl' => ?_⟩
  obtain ⟨b,hb⟩ := h.wf.rf_total r l' hr.reads hl'
  have hnco := h.atomic hb (atom _ hsa) (.inr ⟨l,hs⟩)
  suffices b = s from this ▸ hb
  rcases kind b l' hb with rfl | hba
  · exact (hnco (hw.init_co H h hsa)).elim
  by_contra hne
  exact h.atomic hs (atom _ hba) (.inr ⟨l',hb⟩)
    ((h.wf.co_total b s (H.write hba) (H.write hsa) (hw.overlap hba hsa) hne).resolve_left hnco)

end Word

namespace Source

theorem byte (hs : P.Source G w z r s) (hw : P.Word G w z) (hr : Reading G z r) :
    ∃ l, G.In z l ∧ G.rf s l r := by
  obtain ⟨l,hl⟩ := hw.byte
  exact ⟨l, hl, hs.all l ((hr.fp l).mpr hl)⟩

theorem value (hs : P.Source G w z r s) (hw : P.Word G w z) (h : G.Admitted)
    (hr : Reading G z r) (ho : (G.wv s).obj) : G.rv r = G.wv s := by
  obtain ⟨l,hl⟩ := hw.byte
  classical
  exact h.rv_src hr.reads hs.all ((hr.fp l).mpr hl) ho

theorem before (hs : P.Source G w z r s) (hw : P.Word G w z)
    (hr : Reading G z r) (hsa : P.Arr w s) : G.Before s r ∧ Link G s r := by
  obtain ⟨l,_,hl⟩ := hs.byte hw hr
  exact ⟨.single (.inr (.inr ⟨l,hl⟩)),
    ⟨⟨l,hl⟩,hs.all⟩,hw.atomic _ hsa _ hr.reads hr.object hr.fp hr.ni⟩

theorem of_cause (hs : P.Source G w z r s) (H : P.Rules G) (hw : P.Word G w z)
    (h : G.Admitted) (hr : Reading G z r) (ha : P.Arr w a) (hne : a ≠ r) (hc : G.Cause a r) :
    a = s ∨ G.co a s := by
  obtain ⟨l,hl,hrf⟩ := hs.byte hw hr
  exact or_iff_not_imp_left.mpr fun hne' =>
    h.co_of_cause_rf hrf (H.write ha) ((hw.arr a ha l).mpr hl) hne' hne hc

theorem prior (hs : P.Source G w z r s) (H : P.Rules G) (hw : P.Word G w z)
    (h : G.Admitted) (hr : P.Arr w r) (ha : P.Arr w a) :
    G.co a r ↔ a = s ∨ G.co a s := by
  have rd := H.reading hw hr
  obtain ⟨l,hl,hrf⟩ := hs.byte hw rd
  obtain ⟨hco,hat⟩ := h.rmw_source hrf (H.write hr)
  constructor
  · intro har
    apply or_iff_not_imp_left.mpr
    intro hne
    have hal := (hw.arr a ha l).mpr hl
    have hrf' := h.wf.rf_wf _ _ _ hrf
    apply (h.wf.co_total a s (H.write ha) hrf'.1 ⟨l,hal,hrf'.2.2.1⟩ hne).resolve_right
    exact fun hsa => hat a
      (hw.atomic a ha r rd.reads rd.object rd.fp rd.ni) ⟨hsa, har⟩
  · rintro (rfl | has)
    · exact hco
    · exact h.wf.co_trans a s r has hco (hw.overlap ha hr)

/-- What a thread reads of a word is no older than what it read of it before. -/
theorem mono {s' r' : E} (hs : P.Source G w z r s) (H : P.Rules G) (hw : P.Word G w z)
    (h : G.Admitted) (hr : Reading G z r) (hr' : Reading G z r') (ho : G.obj r) (ho' : G.obj r')
    (hpo : G.po r r') (hb : G.Before r r') (hs' : P.Source G w z r' s') : s = s' ∨ G.co s s' := by
  obtain ⟨l,hl,hrf⟩ := hs.byte hw hr
  obtain ⟨l',hl',hrf'⟩ := hs'.byte hw hr'
  have w1 := h.wf.rf_wf _ _ _ hrf; have w2 := h.wf.rf_wf _ _ _ hrf'
  have in1 : ∀ l, G.In z l → G.In s l := fun l k => (h.wf.rf_wf _ _ _ (hs.all l ((hr.fp l).mpr k))).2.2.1
  have in2 : ∀ l, G.In z l → G.In s' l := fun l k => (h.wf.rf_wf _ _ _ (hs'.all l ((hr'.fp l).mpr k))).2.2.1
  refine or_iff_not_imp_left.mpr fun hne => (h.wf.co_total s s' w1.1 w2.1 ⟨l, in1 l hl, in2 l hl⟩ hne).resolve_right fun hco => ?_
  have hsa : P.Arr w s := hs.kind.resolve_left fun e => by
    subst e
    rcases hs'.kind with rfl | ha
    · exact hne rfl
    · exact h.co_cycle hco (hw.init_co H h ha)
  have hsr : s ≠ r' := by rintro rfl; exact h.time.2 _ _ _ hrf hb
  have hos : G.obj s := let ⟨_, u⟩ := H.modifies hsa; u.obj
  let S : Set E := {r, r', s}
  have rd (x : S) : G.obj x ∧ G.SameFp x z := by
    obtain ⟨x, rfl | rfl | rfl⟩ := x
    · exact ⟨ho, hr.fp⟩
    · exact ⟨ho', hr'.fp⟩
    · exact ⟨hos, (H.reading hw hsa).fp⟩
  let e₁ : S := ⟨r, by simp [S]⟩
  let e₂ : S := ⟨r', by simp [S]⟩
  let e₃ : S := ⟨s, by simp [S]⟩
  have a : G.po (e₁ : E) e₂ ∨ G.Com (e₁ : E) e₂ := .inl hpo
  have b : G.po (e₂ : E) e₃ ∨ G.Com (e₂ : E) e₃ := .inr (.inr (.inr ⟨s', l', hrf', in1 l' hl', hsr.symm, hco⟩))
  have c : G.po (e₃ : E) e₁ ∨ G.Com (e₃ : E) e₁ := .inr (.inl ⟨l, hrf⟩)
  exact h.scPerLoc S (fun a b => .inr ⟨(rd a).1, (rd b).1, fun l => ((rd a).2 l).trans ((rd b).2 l).symm⟩) e₁ (.tail (.tail (.single a) b) c)

end Source
/-- Insert one new seat, where the next phase may have another mode. -/
theorem _root_.Lachesis.Exec.Ring.Seats.next {M : Nat → Mode} (hv : ∀ j, (M j).Valid) (ht : (M m).state (m + 1) ∅ = (M (m + 1)).state (m + 1) ∅) (hs : Seats (M m) S) (hp : p < (M m).slots) (hn : p ∉ S) :
    ∃ n T, Seats (M n) T ∧ ((M m).upd p).eval ((M m).state m S) = some ((M n).state n T) ∧
      ∀ j r, r < (M j).slots → (Seen n T j r ↔ Seen m S j r ∨ j = m ∧ r = p) := by
  have hi := Finset.insert_subset (Finset.mem_range.mpr hp) hs.sub
  rw [Mode.step (hv m) hs.sub hp hn]
  split
  · rename_i he
    have hall := Finset.eq_of_subset_of_card_le hi (by rw [he, Finset.card_range])
    refine ⟨m + 1, ∅, .empty (hv _), by rw [ht], fun j r hr => ?_⟩
    have key : j = m → r ∈ insert p S := fun h => by subst h; rw [hall]; exact Finset.mem_range.mpr hr
    simp only [Seen, Finset.notMem_empty, and_false, or_false]
    by_cases h : j = m
    · have := Finset.mem_insert.mp (key h); grind
    · grind
  · rename_i hn'
    have hle := Finset.card_le_card hi
    rw [Finset.card_range] at hle
    refine ⟨m, _, ⟨hi, lt_of_le_of_ne hle hn'⟩, rfl, fun j r _ => ?_⟩
    simp only [Seen, Finset.mem_insert]
    tauto

theorem _root_.Lachesis.Exec.Ring.Seats.over {M : Nat → Mode} (hv : ∀ j, (M j).Valid) (hs : Seats (M m) S) (h : ∀ p, p < (M j).slots → Seen m S j p) : j < m := by
  rcases h 0 (Mode.valid_slots (hv j)) with h1 | ⟨rfl, -⟩
  · exact h1
  · exact hs.full h

structure History (P : Rota W E) (G : Exec I E) (w : W) (s : E) (m : Nat) (S : Finset Nat) : Prop where
  seats : Seats (P.mode w m) S
  value : G.wv s = (P.mode w m).state m S
  members : ∀ {j p a}, P.arr w j p a → a = s ∨ G.co a s → Seen m S j p
  complete : ∀ {j p}, p < (P.mode w j).slots → Seen m S j p → ∃ a, P.arr w j p a ∧ (a = s ∨ G.co a s)
  links : ∀ {a}, P.Arr w a → G.co a s → G.Before a s ∧ Relation.TransGen (Link G) a s

namespace History

theorem initial (H : P.Rules G) (h : G.Admitted) (hw : P.Word G w z) :
    P.History G w z 0 ∅ := by
  have none : ∀ a, P.Arr w a → ¬G.co a z := fun a ha haz => h.co_cycle (hw.init_co H h ha) haz
  refine ⟨.empty (H.valid w 0), hw.value, ?_, ?_, fun ha hco => (none _ ha hco).elim⟩
  · rintro j p a ha (rfl | hco)
    · exact (hw.fresh (H.reading hw ⟨j,p,ha⟩).reads).elim
    · exact (none a ⟨j,p,ha⟩ hco).elim
  · simp [Seen]

theorem read (hh : P.History G w s m S) (h : G.Admitted) (hw : P.Word G w z)
    (hr : Reading G z r) (hs : P.Source G w z r s) :
    G.rv r = (P.mode w m).state m S := by
  rw [hs.value hw h hr (by simp [hh.value]), hh.value]

theorem order (hh : P.History G w s m S) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (hr : Reading G z r) (hs : P.Source G w z r s)
    (ha : P.Arr w a) (has : a = s ∨ G.co a s) : G.Before a r ∧ Relation.TransGen (Link G) a r := by
  rcases hs.kind with rfl | hsa
  · rcases has with rfl | hco
    · exact (hw.fresh (H.reading hw ha).reads).elim
    · exact (h.co_cycle hco (hw.init_co H h ha)).elim
  obtain ⟨hbef, hop⟩ := hs.before hw hr hsa
  rcases has with rfl | hco
  · exact ⟨hbef, .single hop⟩
  obtain ⟨hab,hobs⟩ := hh.links ha hco
  exact ⟨hab.trans hbef, hobs.tail hop⟩

theorem reached (hh : P.History G w s m S) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (hq : P.Wait w q) (hs : P.Source G w z q s) : P.Reached G w m q := by
  intro j hj p hp
  obtain ⟨a,ha,has⟩ := hh.complete hp (j := j) (.inl hj)
  have ha' : P.Arr w a := ⟨_, _, ha⟩
  have hr := H.waiting h hw hq
  obtain ⟨hbef,hops⟩ := hh.order H h hw hr hs ha' has
  obtain ⟨_,hm⟩ := H.modifies ha'
  obtain ⟨_,hr'⟩ := H.returns h hq
  exact ⟨a,ha,hbef,fun hs => ⟨.inr ⟨hops, hs⟩, fun hrel hacq => .of_obs (.inr ⟨hops, hs⟩) hrel hr'.head hacq
    hs (fun e => hr'.readOnly (e ▸ hm.writes))⟩⟩

theorem push (hh : P.History G w s m S) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (hs : P.Source G w z a s) (ha : P.arr w m p a) (hn : p ∉ S) :
    (∀ x ∈ G.acc? a, x.2.defined) ∧ ∃ n T, P.History G w a n T := by
  have ha' : P.Arr w a := ⟨_, _, ha⟩
  have hr := H.reading hw ha'
  have hm := (H.update ha).modifies (Mode.upd_obj ..)
  obtain ⟨n,T,ht,he,hseen⟩ := Seats.next (H.valid w) (H.turn w m) hh.seats (H.bounds ha) hn
  rw [← hh.read h hw hr hs] at he
  refine ⟨hm.defined (by rw [he]; rfl), n, T, ht, by rw [hm.value, he]; rfl, ?_, ?_, ?_⟩
  · intro j r b hb hba
    apply (hseen _ _ (H.bounds hb)).mpr
    rcases hba with rfl | hco
    · exact .inr (H.seat hb ha)
    exact .inl (hh.members hb ((hs.prior H hw h ha' ⟨_,_,hb⟩).mp hco))
  · intro j r hlt hj
    rcases (hseen j r hlt).mp hj with hj | ⟨rfl,rfl⟩
    · obtain ⟨b,hb,hbs⟩ := hh.complete hlt hj
      exact ⟨b,hb,.inr ((hs.prior H hw h ha' ⟨_,_,hb⟩).mpr hbs)⟩
    exact ⟨a,ha,.inl rfl⟩
  · intro b hb hco
    exact hh.order H h hw hr hs hb ((hs.prior H hw h ha' hb).mp hco)

end History
structure Arrived (P : Rota W E) (G : Exec I E) (w : W) (m : Nat) (a : E) : Prop where
  phase : (G.rv a).phase = m
  defined : ∀ x ∈ G.acc? a, x.2.defined
  history : ∃ k S, P.History G w a k S

structure Returned (P : Rota W E) (G : Exec I E) (w : W) (m : Nat) (q : E) : Prop where
  lower : m ≤ (G.rv q).phase
  seen : P.Reached G w (G.rv q).phase q

theorem Returned.reached (hr : P.Returned G w m q) : P.Reached G w m q :=
  fun _ hj => hr.seen _ (lt_of_lt_of_le hj hr.lower)

structure Good (P : Rota W E) (G : Exec I E) (e : E) : Prop where
  arr : ∀ {w m p}, P.arr w m p e → P.Arrived G w m e
  wait : ∀ {w m}, P.wait w m e → P.Returned G w m e

def EarlierGood (P : Rota W E) (G : Exec I E) (e : E) : Prop :=
  ∀ {x}, G.Before x e → ¬G.IsInit x → P.Good G x

namespace EarlierGood

theorem earlier (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted) : P.Earlier G e := by
  intro w m q hq hqe
  obtain ⟨_,hr⟩ := H.returns h (show P.Wait w q from ⟨m,hq⟩)
  exact ((ih hqe hr.ni).wait hq).reached

theorem history (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (hr : Reading G z e) (hs : P.Source G w z e s) :
    ∃ m S, P.History G w s m S := by
  rcases hs.kind with rfl | ha
  · exact ⟨_, _, .initial H h hw⟩
  have h' := ih (hs.before hw hr ha).1 (H.reading hw ha).ni
  obtain ⟨_,_,ha⟩ := ha
  exact (h'.arr ha).history

theorem before_co (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (he : P.Arr w e) (ha : P.Arr w a) (hb : G.Before a e) :
    G.co a e := by
  have hne : a ≠ e := by rintro rfl; exact h.time.1 _ hb
  apply (h.wf.co_total _ _ (H.write ha) (H.write he) (hw.overlap ha he) hne).resolve_right
  intro hco
  have h' := ih hb (H.reading hw ha).ni
  obtain ⟨_,_,ha⟩ := ha
  obtain ⟨_,_,hh⟩ := (h'.arr ha).history
  exact h.time.1 _ (hb.trans (hh.links he hco).1)

/-- Reuse provides a lower bound on the update's phase. -/
theorem lower (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (he : P.arr w m p e) (hs : P.Source G w z e s)
    (hh : P.History G w s k S) : m ≤ k := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ j =>
    have hpast := ih.earlier H h
    obtain ⟨q,hq,hqe⟩ := H.reuse he hpast
    apply Nat.succ_le_of_lt
    apply hh.seats.over (H.valid w)
    intro r hr
    obtain ⟨a,ha,haq,_⟩ := hpast w _ q hq hqe j (Nat.lt_succ_self _) r hr
    have he' : P.Arr w e := ⟨_,_,he⟩
    have ha' : P.Arr w a := ⟨_,_,ha⟩
    have hco := ih.before_co H h hw he' ha' (haq.trans hqe)
    exact hh.members ha ((hs.prior H hw h he' ha').mp hco)

theorem arrived (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted)
    (he : P.arr w m p e) : P.Arrived G w m e := by
  have he' : P.Arr w e := ⟨_,_,he⟩
  obtain ⟨z,hw⟩ := H.word w ⟨e,.inl he'⟩
  have hr := H.reading hw he'
  obtain ⟨s,hs⟩ := hw.source H h hr (earlier ih H h)
  obtain ⟨k,S,hh⟩ := ih.history H h hw hr hs
  have hn : ¬Seen k S m p := by
    intro hseen
    obtain ⟨a,ha,has⟩ := hh.complete (H.bounds he) hseen
    have := H.unique ha he
    subst a
    exact h.wf.co_irrefl e ((hs.prior H hw h he' he').mpr has)
  have heq := Nat.le_antisymm (ih.lower H h hw he hs hh) (Nat.le_of_not_lt (fun hm => hn (.inl hm)))
  subst k
  obtain ⟨hdef,hpost⟩ := hh.push H h hw hs he (fun hmem => hn (.inr ⟨rfl,hmem⟩))
  exact ⟨by rw [hh.read h hw hr hs, Mode.state_phase], hdef, hpost⟩

private theorem parity {d : Mode} (hn : d.named = false)
    (h : (Cond.parity (m % 2 == 0)).eval (d.state k S) = some true)
    (hf : m ≤ k+1) : m ≤ k := by
  cases d <;> simp [Mode.named, Mode.state, Cond.eval] at hn h
  all_goals split at h <;> omega

theorem returned (ih : P.EarlierGood G q) (H : P.Rules G) (h : G.Admitted)
    (hq : P.wait w m q) : P.Returned G w m q := by
  have hq' : P.Wait w q := ⟨_,hq⟩
  obtain ⟨z,hw⟩ := H.word w ⟨q,.inr hq'⟩
  have hr := H.waiting h hw hq'
  obtain ⟨s,hs⟩ := hw.source H h hr (earlier ih H h)
  obtain ⟨k,S,hh⟩ := ih.history H h hw hr hs
  have hv := hh.read h hw hr hs
  have hv' : (G.rv q).phase = k := by rw [hv, Mode.state_phase]
  refine ⟨?_, by rw [hv']; exact hh.reached H h hw hq' hs⟩
  rw [hv']
  rcases H.test hq with ⟨hn,hc⟩ | ⟨hn,j,r,a,rfl,ha,hcause,hc⟩
  · have ha := hc.returns h
    have hans := ha.answers
    rw [hv] at hans
    apply parity ((H.kind w k).trans hn) hans
    match m with
    | 0 | 1 => omega
    | j+2 =>
      suffices j < k by omega
      obtain ⟨r,hr₀,hpo | ⟨hb,hca⟩⟩ := H.floor hq hn
      rotate_left
      · -- the wait before is another thread's, and all that it heard is ordered before this one
        have hw₀ : P.Wait w r := ⟨_,hr₀⟩
        have seen := ((ih hb (H.waiting h hw hw₀).ni).wait hr₀).reached
        apply hh.seats.over (H.valid w)
        intro p hp
        obtain ⟨a,ha',hba,hsy⟩ := seen j (Nat.lt_succ_self j) p hp
        have hu : P.Arr w a := ⟨_,_,ha'⟩
        have hne : a ≠ q := by rintro rfl; exact (hc.returns h).readOnly (H.write hu)
        exact hh.members ha' (hs.of_cause H hw h hr hu hne (hca a hu hba hsy))
      have hw₀ : P.Wait w r := ⟨_,hr₀⟩
      obtain ⟨c₀,ret₀⟩ := H.returns h hw₀
      have hb : G.Before r q := .single (.inl (.inl ⟨.inl ret₀.blocks, hpo, .inr ⟨.inr (.inl (hc.obj rfl)), .inr (.inl fun hw => hw.2 ha.reads)⟩⟩))
      have hr' := H.waiting h hw hw₀
      have ih₀ : P.EarlierGood G r := fun hx hi => ih (hx.trans hb) hi
      obtain ⟨s₀,hs₀⟩ := hw.source H h hr' (earlier ih₀ H h)
      obtain ⟨k₀,S₀,hh₀⟩ := ih₀.history H h hw hr' hs₀
      have low := ((ih hb hr'.ni).wait hr₀).lower
      rw [hh₀.read h hw hr' hs₀, Mode.state_phase] at low
      have a₀ : Acquire G r (.parity ((j+1) % 2 == 0)) := (H.test hr₀).elim (·.2) fun t => by rw [hn] at t; cases t.1
      have le := hs₀.mono H hw h hr' hr (a₀.obj rfl) (hc.obj rfl) hpo hb hs
      apply hh.seats.over (H.valid w)
      intro p hp
      obtain ⟨a,ha',has⟩ := hh₀.complete hp (j := j) (.inl low)
      refine hh.members ha' ?_
      have hu : P.Arr w a := ⟨_,_,ha'⟩
      rcases le with rfl | le
      · exact has
      rcases has with rfl | has
      · exact .inr le
      · obtain ⟨l,hl⟩ := hw.byte
        refine .inr (h.wf.co_trans _ _ _ has le ⟨l, (hw.arr a hu l).mpr hl, ?_⟩)
        rcases hs.kind with rfl | hsa
        · exact hl
        · exact (hw.arr _ hsa l).mpr hl
  · have ha' : P.Arr w a := ⟨_,_,ha⟩
    have ret := hc.returns h
    have hne : a ≠ q := fun e => ret.readOnly (e ▸ H.write ha')
    have has := hs.of_cause H hw h hr ha' hne hcause
    have hbefore := (hh.order H h hw hr hs ha' has).1
    have hphase := ((ih hbefore (H.reading hw ha').ni).arr ha).phase
    have hans := ret.answers
    rw [hphase, hv] at hans
    rw [← H.kind w k] at hn
    cases hmode : P.mode w k <;> simp [hmode,Mode.named,Mode.state,Cond.eval] at hn hans
    omega

end EarlierGood

/-- Simultaneously validate the labels of all updates and returned waits. -/
theorem Rules.good (H : P.Rules G) (h : G.Admitted) (e : E) : P.Good G e := by
  refine before_induction (P := P.Good G) h H.finite ?_ e
  intro x ih
  have good : P.EarlierGood G x := fun {y} => ih y
  exact ⟨good.arrived H h, good.returned H h⟩

theorem Rules.earlier (H : P.Rules G) (h : G.Admitted) (e : E) : P.Earlier G e :=
  fun _ _ q hq _ => ((H.good h q).wait hq).reached

theorem Rules.return_path (H : P.Rules G) (h : G.Admitted) (ha : P.arr w (m+1) p a) :
    ∃ q, P.wait w (m+1) q ∧ G.Before q a ∧ (G.rv q).phase = m+1 := by
  obtain ⟨q,hq,hbef⟩ := H.reuse ha (H.earlier h a)
  have hr := (H.good h q).wait hq
  refine ⟨q,hq,hbef,Nat.le_antisymm (Nat.le_of_not_lt ?_) hr.lower⟩
  intro hlt
  obtain ⟨a',ha',hbef',_⟩ := hr.seen _ hlt _ (H.bounds ha)
  have := H.unique ha' ha
  subst a'
  exact h.time.1 _ (hbef.trans hbef')

/-- Only the initialization and memory's own initial write can be writes
without reads. Neither can intervene after a query of the object. -/
theorem Word.no_reset (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted)
    (ha : P.Arr w a) (hr : Reading G z q) :
    ¬∃ s l f, G.rf s l q ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a := by
  rintro ⟨s,l,f,hrf,hf,hsf,hfa⟩
  obtain ⟨hfw,_,l',hfl,hal⟩ := h.wf.co_wf _ _ hfa
  obtain ⟨hs,_,hov⟩ := h.wf.co_wf _ _ hsf
  rcases hw.cover f hfw ⟨l',hfl,(hw.arr _ ha l').mp hal⟩ (H.earlier h _) with ⟨hi,_⟩ | rfl | hf'
  · have hne : f ≠ s := by rintro rfl; exact h.wf.co_irrefl _ hsf
    obtain ⟨k,hk,hk'⟩ := hov
    exact h.co_cycle hsf (h.wf.co_init _ _ hi hs ⟨k,hk',hk⟩ hne)
  · obtain ⟨b,hb⟩ := hw.source H h hr (H.earlier h _)
    have hq := (h.wf.rf_wf _ _ _ hrf).2.2.2
    have := h.wf.rf_unique _ _ _ _ hrf (hb.all l hq)
    subst b
    rcases hb.kind with rfl | ha'
    · exact h.wf.co_irrefl _ hsf
    exact h.co_cycle hsf (hw.init_co H h ha')
  · exact hf (H.reading hw hf').reads

/-- An update of a phase after the first has the wait that D58 asks for. -/
theorem Rules.waited (H : P.Rules G) (h : G.Admitted) (hm : (P.mode w 0).named = false) (ha' : P.Arr w a) (hpos : (G.rv a).phase ≥ 1) :
    ∃ w, (∃ x ∈ G.acc? w, x.2.query ∧ x.2.answers) ∧ G.SameFp w a ∧ (G.rv w).phase = (G.rv a).phase ∧ G.BaseOrBefore w a ∧ ¬∃ s l f, G.rf s l w ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a := by
  obtain ⟨m,p,ha⟩ := ha'
  have hp := ((H.good h a).arr ha).phase
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨q,hq,hbef,heq⟩ := H.return_path h ha
    have ha' : P.Arr w a := ⟨_,_,ha⟩
    have hq' : P.Wait w q := ⟨_,hq⟩
    obtain ⟨z,hw⟩ := H.word w ⟨a,.inl ha'⟩
    have hr := H.waiting h hw hq'
    have hfp : G.SameFp q a := fun l => (hr.fp l).trans (hw.arr a ha' l).symm
    rcases H.test hq with ⟨_,hc⟩ | ⟨hnamed,_⟩
    · exact ⟨q,(hc.returns h).query _ rfl,hfp,heq.trans hp.symm,.inr hbef,hw.no_reset H h ha' hr⟩
    · rw [hm] at hnamed; cases hnamed

theorem Rules.test_defined (H : P.Rules G) (h : G.Admitted) (hw : P.Word G w z)
    (hn : (P.mode w 0).named = false) (hfp : G.SameFp q z)
    {t r k fp sem odd v} (hq : G.ev q = .own t r k (.acc ⟨fp, .read sem (.test (.parity odd)) v⟩)) :
    ∀ x ∈ G.acc? q, x.2.defined := by
  have hr : Reading G z q :=
    ⟨by simp [Reads, acc?, hq, Op.reads], not_init_own hq,
      .inl (by simp [obj, acc?, hq, Op.obj, Cond.obj]), hfp⟩
  obtain ⟨s,hs⟩ := hw.source H h hr (H.earlier h _)
  have ih : P.EarlierGood G q := fun _ _ => H.good h _
  obtain ⟨m,S,hh⟩ := ih.history H h hw hr hs
  have hrv : G.rv q = v := by simp [rv,acc?,hq,Op.rv?]
  have hv := hrv.symm.trans (hh.read h hw hr hs)
  rw [← H.kind w m] at hn
  cases he : P.mode w m <;> simp [he, Mode.named] at hn
  all_goals simp [acc?, hq, hv, he, Mode.state, Op.defined, Cond.eval]

end Rota
end Lachesis.Exec.Ring
#print axioms Lachesis.Exec.Ring.Rota.Rules.waited
#print axioms Lachesis.Exec.Ring.Rota.Rules.good
