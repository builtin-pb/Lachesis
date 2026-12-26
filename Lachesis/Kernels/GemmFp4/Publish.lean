import Kernels.GemmFp4.Handle
import Proofs.Kit.One

/-! # Barrier 2 publishes the base

The first five warps can contribute at most 160 arrivals in all.
A completed wait implies that all 160 have arrived, including the lane
that stores the base. -/
namespace Lachesis.GemmFp4
open Front Exec
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {issued : Thread ℓ → List (StepOut Loc)}
  {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- An arrival at the barrier between allocation and use of the base. -/
def Arrived (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (t : Thread ℓ) (a : E) (i : Nat) : Prop :=
  ∃ v, X.ev a = .own t (t,i) 2 (.acc ⟨[.bar t.1 2],.rmw (.strong (.relaxed,.release) .cta)
    (.bar (160,none) 0 160 1) none v⟩)

/-- Per-thread facts needed to count the arrivals, including those in issued tails. -/
structure Participants (issued : Thread ℓ → List (StepOut Loc)) (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  alone : ∀ c e l, X.In e (.bar c 2) → X.In e l → l = .bar c 2
  who : ∀ c e, ¬X.IsInit e → X.Writes e → X.In e (.bar c 2) →
    ∃ t i, t.1.val = c ∧ t.2.val < 160 ∧ Arrived X t e i
  once : ∀ t a b i j, Arrived X t a i → Arrived X t b j → a = b
  leader : ∀ t a i, t.2.val = 0 → Arrived X t a i →
    ∃ j < i, ∃ r, (issued t)[j]? = some r ∧ Grant t r

private theorem full_count {I : Ids} {G : Exec I E} {l : I.Loc} [I.One] {A : Finset E}
    (ad : G.Admitted) (hone : ∀ e l', G.In e l → G.In e l' → l' = l)
    (hwA : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A)
    (harr : ∀ a ∈ A, ∃ t r k s u, G.ev a = .own t r k (.acc ⟨[l],.rmw s (.bar (160,none) 0 160 1) none u⟩))
    (hinit : ∀ w, G.IsInit w → G.In w l → G.wv w = .bar ⟨[],0,(0,none),0⟩)
    (hsum : ∑ _ ∈ A, 1 ≤ 160) {t : I.Th} {r : I.Rec} {k : Nat} {v : Val} {b : E}
    (hb : G.ev b = .own t r k (.acc ⟨[l], .read (.strong .acquire .cta) (.wait (.past 0)) v⟩)) :
    160 ≤ A.card := by
  classical
  have hrd : G.Reads b := by simp [Exec.Reads, acc?, hb, Op.reads]
  have hbl : G.In b l := by simp [Exec.In, Exec.fp, Ev.fp, hb]
  have hans := ad.blocks_answers hb (by simp [Op.blocks])
  have hrv0 : G.rv b = v := by simp [Exec.rv, hb, Op.rv?, acc?]
  obtain ⟨w, hrf⟩ := ad.wf.rf_total b _ hrd hbl
  obtain ⟨hww, -, hlw, -⟩ := ad.wf.rf_wf w _ b hrf
  rcases hwA w hww hlw with hwi | hw
  · have hrv := ad.rv_one hone hrf (by simp [hinit w hwi hlw, Val.obj])
    rw [hrv0, hinit w hwi hlw] at hrv
    rw [hrv] at hans; simp [Op.answers, Cond.eval, BarState.phase] at hans
  · obtain ⟨c, hc, hc'⟩ := bar_state ad hone hwA harr hinit hsum (fun _ _ => Nat.one_pos) w hw
    have hwn : w ∉ A.filter (G.co · w) := fun hm' => ad.wf.co_irrefl w (Finset.mem_filter.1 hm').2
    have h9 := Finset.card_le_card (Finset.insert_subset hw (Finset.filter_subset (G.co · w) A))
    rw [Finset.card_insert_of_notMem hwn] at h9
    by_contra hlt
    have hwv : G.wv w = ((Upd.bar (160, none) 0 160 1).eval (G.rv w)).getD (G.rv w) := by
      obtain ⟨t, r, k, s, u, he⟩ := harr w hw
      simp [Exec.wv, Exec.rv, he, Op.rv?, acc?]
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_one] at hc hc'
    have : ∃ s, G.wv w = .bar ⟨[], s, (160, none), 0⟩ := by
      rw [hwv, hc]
      rcases hc' with rfl | h0
      · refine ⟨(A.filter (G.co · w)).card + 1, ?_⟩
        simp [Upd.eval, BarState.arrive]; omega
      · rw [h0]; exact ⟨1, by simp [Upd.eval, BarState.arrive]⟩
    obtain ⟨s, h10⟩ := this
    have hrv := ad.rv_one hone hrf (by simp [h10, Val.obj])
    rw [hrv0, h10] at hrv
    rw [hrv] at hans; simp [Op.answers, Cond.eval, BarState.phase] at hans

private theorem published {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop) (ad : X.Admitted)
    (crew : Participants issued X) {t : Thread ℓ} {a₀ b : E} {j : Nat} {v : Val}
    (writes : X.Writes a₀) (real : ¬X.IsInit a₀) (at_ : X.In a₀ (.bar t.1 2))
    (hb : X.ev b = .own t (t,j) 3 (.acc ⟨[.bar t.1 2], .read (.strong .acquire .cta)
      (.wait (.past (X.rv a₀).phase)) v⟩)) :
    ∃ (u : Thread ℓ), ∃ a i, u.1.val = t.1.val ∧ u.2.val = 0 ∧ Arrived X u a i ∧ X.Sync a b := by
  classical
  let A := hx.events.finite_noninitial.toFinset.filter fun e => X.Writes e ∧ X.In e (.bar t.1 2)
  have mem (a) : a ∈ A ↔ ¬X.IsInit a ∧ X.Writes a ∧ X.In a (.bar t.1 2) :=
    Finset.mem_filter.trans (and_congr_left' hx.events.finite_noninitial.mem_toFinset)
  have who : ∀ a ∈ A, ∃ u i, u.1.val = t.1.val ∧ u.2.val < 160 ∧ Arrived X u a i := by
    intro a ha
    obtain ⟨no,w,at_⟩ := (mem a).mp ha
    exact crew.who _ _ no w at_
  have : Nonempty (Thread ℓ) := ⟨t⟩
  choose! U K cta low arr using who
  have inj : Set.InjOn (fun a => (U a).2.val) A := by
    intro a ha b hb eq
    have same : U a = U b := Prod.ext (Fin.ext ((cta a ha).trans (cta b hb).symm)) (Fin.ext eq)
    exact crew.once _ _ _ _ _ (same ▸ arr a ha) (arr b hb)
  have within : ∀ a ∈ A, (U a).2.val ∈ Finset.range 160 := fun a ha => Finset.mem_range.mpr (low a ha)
  have le : A.card ≤ 160 := by simpa using Finset.card_le_card_of_injOn _ within inj
  have harr : ∀ a ∈ A, ∃ u r k s x, X.ev a = .own u r k (.acc ⟨[.bar t.1 2],.rmw s
      (.bar (160,none) 0 160 1) none x⟩) := by
    intro a ha
    obtain ⟨x,e⟩ := arr a ha
    rw [cta a ha] at e
    exact ⟨_,_,_,_,_,e⟩
  have init : ∀ w, X.IsInit w → X.In w (.bar t.1 2) → X.wv w = .bar ⟨[],0,(0,none),0⟩ := by
    rintro w ⟨l,v,ev⟩ at_
    obtain rfl : .bar t.1 2 = l := by simpa [In,fp,ev] using at_
    rw [wv,ev,hx.events.initial_value ev]; rfl
  have hw : ∀ w, X.Writes w → X.In w (.bar t.1 2) → X.IsInit w ∨ w ∈ A :=
    fun w wr at_ => (em (X.IsInit w)).imp_right fun h => (mem w).mpr ⟨h,wr,at_⟩
  have sum : ∑ _ ∈ A, 1 ≤ 160 := by simpa using le
  have inA := (mem a₀).mpr ⟨real,writes,at_⟩
  have wait := hb
  rw [bar_phase ad (crew.alone _) hw harr init sum (fun _ _ => Nat.one_pos) _ inA] at wait
  have ge := full_count ad (crew.alone _) hw harr init sum wait
  have image : 0 ∈ A.image (fun a => (U a).2.val) := by
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr within)
      (by rw [Finset.card_image_of_injOn inj,Finset.card_range]; exact ge)]
    exact Finset.mem_range.mpr (by decide)
  obtain ⟨a,ha,zero⟩ := Finset.mem_image.mp image
  refine ⟨U a,a,K a,cta a ha,zero,arr a ha,?_⟩
  obtain ⟨_,ea⟩ := arr a ha
  refine LemSync.bar_sync ad (crew.alone _) hw harr init sum (fun _ _ => Nat.one_pos) hb inA ?_ ha ?_
  · rw [hx.events.own_cta ea,hx.events.own_cta hb]; exact cta a ha
  · simp [Exec.rel,acc?,ea,Op.rel]

theorem ordered (h : Contract ℓ text.program) {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop)
    (ad : X.Admitted) (crew : Participants issued X) : Ordered issued X := by
  intro t i s run quiet site e v re
  obtain ⟨j,lt,a₀,b,_,wr,real,at_,eb⟩ := gate_wait hx (hx.past re) run quiet site
  obtain ⟨u,a,k,cta,zero,arr,sync⟩ := published hx ad crew wr real at_ eb
  obtain ⟨n,early,r,row,g⟩ := crew.leader _ _ _ zero arr
  obtain ⟨p,_,put,_⟩ := g.stages h
  have seen : ownAt issued u n (if rank u = 1 then 3 else 6) 0 =
      some (.acc ⟨bytes u.1 hand 4,.write .weak (unitCols * p)⟩) := by
    rw [ownAt,row,Option.bind_some,put]; rfl
  obtain ⟨_,ea⟩ := arr
  obtain ⟨w,ew⟩ := hx.prior ea (.inl early) seen
  rw [cta] at ew
  refine ⟨w,u,_,_,_,ew,?_⟩
  exact (hx.events.access_order ew ea (.inl early)).base.trans
    ((sync.base (not_restrictedFence_acc ea) (not_restrictedFence_acc eb)).trans
      (hx.events.access_order eb re (.inl lt)).base)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.ordered
