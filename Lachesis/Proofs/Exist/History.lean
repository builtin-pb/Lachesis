import Proofs.Exist.Base
import Proofs.Kit.Realizable.Stable

/-!
# From a scan to answers in an execution

At each boundary an actual event supplies each location. It is the unique
highest-ranked write among the events passed, and has the footprint and
value remembered by the scan. Each read therefore has precisely the sources
needed to apply its choice. This works for full and partial executions alike.
-/

namespace Lachesis.Exist

open Realizable (Answers keep latest)

variable {Cta Clu L : Type} [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L]

section Scan

variable {T E F A : Type} [DecidableEq T]
  {G : Exec (ids T Cta Clu L) E} {ρ : E → Nat} {D : E → Prop}
  {d : L → Space} {M : Mem L} {x : Effect L} {e : E}

/-- The two facts needed to assemble numeric return values. -/
structure Layout (G : Exec (ids T Cta Clu L) E) : Prop where
  widths : ∀ r, G.Reads r → ∃ k, ∀ l ∈ G.fp r, (G.space l).bits = k
  writers : ∀ w, G.Writes w → (G.fp w).Nodup

/-- A position in the execution has the indicated access projections. -/
structure Matches (G : Exec (ids T Cta Clu L) E) (e : E) (x : Effect L) : Prop where
  fp : G.fp e = x.fp
  read : ∀ v, x.rv = some v ↔ G.Reads e ∧ G.rv e = v
  write : ∀ v, x.wv = some v ↔ G.Writes e ∧ G.wv e = v
  wait : x.wait ↔ ∀ a ∈ G.acc? e, a.2.blocks → a.2.answers

def Answered (G : Exec (ids T Cta Clu L) E) (r : E) : Prop :=
  (∀ a ∈ G.acc? r, a.2.blocks → a.2.answers) ∧
  (G.Reads r → ¬G.IsInit r → G.Returns (fun w l => G.rf w l r) (G.fp r) (G.rv r))

theorem Snapshot.next (h : Snapshot G ρ D M) (hx : Matches G e x)
    (past : ∀ z, D z → ρ z < ρ e) :
    Snapshot G ρ (fun z => D z ∨ z = e) (x.advance M) := by
  intro l
  by_cases updated : G.Writes e ∧ G.In e l
  · refine ⟨e, .inr rfl, updated.1, updated.2, ?_, ?_⟩
    · have hl := updated.2
      rw [Exec.In, hx.fp] at hl
      simp only [Effect.advance, (hx.write _).mpr ⟨updated.1,rfl⟩, Mem.put, ite_eq_left hl, hx.fp]
    · rintro z (hz | rfl) _ _
      · exact .inr (past z hz)
      · exact .inl rfl
  obtain ⟨w,hw,hwr,hl,he,hm⟩ := h l
  refine ⟨w,.inl hw,hwr,hl,he.trans ?_,?_⟩
  · unfold Effect.advance
    cases hv : x.wv with
    | none => rfl
    | some v =>
      have hn : l ∉ x.fp := fun h => updated ⟨((hx.write v).mp hv).1,by rwa [Exec.In,hx.fp]⟩
      simp only [Mem.put, ite_eq_right hn]
  · rintro z (hz | rfl) hzw hzl
    · exact hm z hz hzw hzl
    · exact (updated ⟨hzw,hzl⟩).elim

theorem Snapshot.read (h : Snapshot G ρ D M) (hx : Matches G e x)
    (before : ∀ z, G.Writes z → (D z ↔ ρ z < ρ e))
    (rf : ∀ w l, G.rf w l e ↔ Gen.Latest G ρ w l e)
    (sp : G.space = d) (layout : Layout G)
    (ok : x.Ok d M) : Answered G e := by
  refine ⟨hx.wait.mp ok.2,fun hr hn => ?_⟩
  rw [hx.fp]
  refine ok.1 _ ((hx.read _).mpr ⟨hr,rfl⟩) ?_ ?_ G _ sp ?_ ?_
  · rw [← sp,← hx.fp]
    exact layout.widths e hr
  · intro l _
    obtain ⟨w,_,hw,_,he,_⟩ := h l
    rw [← he]
    exact layout.writers w hw
  · intro w l hw
    obtain ⟨_,_,hl,ww,wl,wb,wm⟩ := (rf w l).mp hw
    rw [Exec.In,hx.fp] at hl
    refine ⟨hl,?_⟩
    obtain ⟨z,hz,zw,zl,he,hm⟩ := h l
    rcases hm _ ((before _ ww).mpr wb) ww wl with eq | lt
    · rwa [eq]
    · exact (not_lt_of_ge (wm z zw zl ((before _ zw).mp hz)) lt).elim
  · intro l hl
    obtain ⟨w,hw,ww,wl,_,hm⟩ := h l
    refine ⟨w,(rf w l).mpr ⟨hr,hn,by rwa [Exec.In,hx.fp],ww,wl,(before _ ww).mp hw,?_⟩⟩
    intro z zw zl zlt
    rcases hm _ ((before _ zw).mpr zlt) zw zl with rfl | hz
    · exact le_rfl
    · exact hz.le

theorem not_access_answered (h : ¬G.Reads e) : Answered G e := by
  refine ⟨?_,fun hr => (h hr).elim⟩
  rintro ⟨p,a⟩ ha hb
  change G.acc? e = some _ at ha
  unfold Exec.Reads at h
  rw [ha] at h
  cases a <;> simp_all [Op.blocks,Op.reads]

/-- Erasing event names gives the list used by the scan. Sorting and
coverage only concern the accesses. -/
theorem scan_answers (name : E → A) (inj : Function.Injective name) (rank : A → Nat)
    (rk : ∀ e, ρ e = rank (name e))
    (rf : ∀ r w l, G.rf w l r ↔ Gen.Latest G ρ w l r)
    (sp : G.space = d) (layout : Layout G)
    (xs : List (A × Effect L))
    (occurs : ∀ x ∈ xs, ∃ e, name e = x.1 ∧ Matches G e x.2)
    (order : xs.Pairwise fun x y => rank x.1 < rank y.1)
    (cover : ∀ e, G.IsMemOp e → D e ∨ ∃ x ∈ xs, name e = x.1)
    (past : ∀ z, D z → ∀ x ∈ xs, ρ z < rank x.1)
    (old : ∀ e, D e → Answered G e)
    (snap : Snapshot G ρ D M)
    (scan : Scan d M (xs.map Prod.snd)) :
    Answers G ∧ Snapshot G ρ (fun _ => True) ((xs.map Prod.snd).foldl Effect.advance M) := by
  induction xs generalizing M D with
  | nil =>
    have all (e) : Answered G e := by
      by_cases hr : G.Reads e
      · rcases cover e (.inl hr) with h | ⟨_,h,_⟩
        · exact old e h
        · contradiction
      · exact not_access_answered hr
    refine ⟨⟨fun e => (all e).1, fun e => (all e).2⟩,fun l => ?_⟩
    obtain ⟨w,_,hw,hl,he,hm⟩ := snap l
    refine ⟨w,trivial,hw,hl,he,fun z _ hz => hm z ?_ hz⟩
    simpa using cover z (.inr hz)
  | cons x xs ih =>
    obtain ⟨e,he,hx⟩ := occurs x List.mem_cons_self
    have eq := (rk e).trans (congrArg rank he)
    have first (z) (hz : D z) : ρ z < ρ e := (past z hz _ List.mem_cons_self).trans_eq eq.symm
    obtain ⟨hlt,ord⟩ := List.pairwise_cons.mp order
    have cases' (z) (hz : G.IsMemOp z) : (D z ∨ z = e) ∨ ∃ y ∈ xs, name z = y.1 := by
      rcases cover z hz with h | ⟨y,hy,hy'⟩
      · exact .inl (.inl h)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl (.inr (inj (hy'.trans he.symm)))
      · exact .inr ⟨_,hy,hy'⟩
    have prior (z) (hz : G.Writes z) : D z ↔ ρ z < ρ e := by
      refine ⟨first _,fun h => ?_⟩
      rcases cases' z (.inr hz) with (hd | rfl) | ⟨y,hy,hy'⟩
      · exact hd
      · exact (lt_irrefl _ h).elim
      · rw [rk,hy',eq] at h
        exact (lt_asymm h (hlt y hy)).elim
    rw [List.map_cons,Scan] at scan
    rw [List.map_cons,List.foldl_cons]
    refine ih (D := fun z => D z ∨ z = e) (fun y hy => occurs y (List.mem_cons_of_mem x hy))
      ord cases' ?_ ?_ (snap.next hx first) scan.2
    · rintro z (hz | rfl) y hy
      · exact past z hz y (List.mem_cons_of_mem x hy)
      · rw [eq]; exact hlt y hy
    · rintro z (hz | rfl)
      · exact old z hz
      · exact snap.read hx prior (rf _) sp layout scan.1

end Scan

/-! ## Preserving a cut as an execution grows

The old records retain their event names. The execution may now choose
only a subset of the new stages. All old sources remain in the selection,
and rank comparisons between them survive the larger encoding. -/

section Embedding

variable {T E F U : Type} [DecidableEq T]
  {G : Exec (ids T Cta Clu L) E} {H : Exec (ids T Cta Clu L) F}
  {ρ : E → Nat} {σ : F → Nat} {M : Mem L}

theorem map_inj {I : Ids} [I.One] {f : E → F} [Nonempty E] (h : Function.Injective f) :
    Function.Injective (Event.mapE (I := I) f) := by
  intro x y he
  have hh := congrArg (Event.mapE (Function.invFun f)) he
  have inv : Function.invFun f ∘ f = id := funext (Function.leftInverse_invFun h)
  simpa only [Event.mapE_mapE, inv, Real.mapE_id] using hh

/-- Agreement about a pair of corresponding events. -/
structure Same (G : Exec (ids T Cta Clu L) E) (H : Exec (ids T Cta Clu L) F)
    (e : E) (u : F) : Prop where
  fp : H.fp u = G.fp e
  reads : H.Reads u ↔ G.Reads e
  writes : H.Writes u ↔ G.Writes e
  init : H.IsInit u ↔ G.IsInit e
  rv : H.rv u = G.rv e
  wv : H.wv u = G.wv e
  wait : (∀ a ∈ H.acc? u, a.2.blocks → a.2.answers) ↔
    (∀ a ∈ G.acc? e, a.2.blocks → a.2.answers)

theorem rename_rv {f : E → F} {e : E} (h : (G.ev e).mapE f = H.ev (f e)) :
    H.rv (f e) = G.rv e := by
  rw [Exec.rv, Exec.acc?, ← h, Exec.rv, Exec.acc?]
  cases G.ev e with
  | init => rfl
  | unit _ a => obtain ⟨_,a⟩ := a; cases a <;> rfl
  | own _ _ _ y =>
    cases y with
    | acc a => obtain ⟨_,a⟩ := a; cases a <;> rfl
    | _ => rfl

theorem same_of_rename {f : E → F} (h : ∀ e, (G.ev e).mapE f = H.ev (f e)) (e : E) :
    Same G H e (f e) := by
  refine ⟨?_,?_,?_,?_,rename_rv (h e),?_,?_⟩
  all_goals
    simp only [Exec.fp, Exec.Reads, Exec.Writes, Exec.IsInit, Exec.wv, Exec.acc?, ← h]
    cases G.ev e with
    | init => simp [Event.mapE]
    | own _ _ _ y =>
      cases y with
      | acc a => first | (obtain ⟨_,o⟩ := a; cases o <;> rfl) | simp [Event.mapE]
      | _ => simp [Event.mapE]
    | unit _ a =>
      obtain ⟨_,o⟩ := a
      cases o <;> first | rfl | exact rename_rv (h _) | simp [Event.mapE]

theorem Same.mem {e : E} {u : F} (h : Same G H e u) (l : L) : H.In u l ↔ G.In e l := by
  simp only [Exec.In,h.fp]

theorem Same.matches {e : E} {u : F} {x : Effect L} (h : Same G H e u) (hx : Matches G e x) :
    Matches H u x := by
  refine ⟨h.fp.trans hx.fp,fun v => ?_,fun v => ?_,hx.wait.trans h.wait.symm⟩
  · rw [hx.read,h.rv,h.reads]
  · rw [hx.write,h.wv,h.writes]

theorem Same.symm {e : E} {u : F} (h : Same G H e u) : Same H G u e :=
  ⟨h.fp.symm,h.reads.symm,h.writes.symm,h.init.symm,h.rv.symm,h.wv.symm,h.wait.symm⟩

theorem Snapshot.embed {f : E → F} (same : ∀ e, Same G H e (f e))
    (ord : ∀ a b, ρ a < ρ b ↔ σ (f a) < σ (f b))
    (h : Snapshot G ρ (fun _ => True) M) : Snapshot H σ (· ∈ Set.range f) M := by
  intro l
  obtain ⟨w,_,hw,hl,he,hm⟩ := h l
  refine ⟨f w,⟨_,rfl⟩,(same _).writes.mpr hw,((same _).mem l).mpr hl,
    by rw [(same w).fp,(same w).wv,he],?_⟩
  rintro _ ⟨z,rfl⟩ hz hz'
  exact (hm z trivial ((same z).writes.mp hz) (((same z).mem _).mp hz')).imp
    (congrArg f) (ord _ _).mp

theorem old_answer {f : E → F} (same : ∀ e, Same G H e (f e))
    (space : H.space = G.space) (ord : ∀ a b, ρ a < ρ b ↔ σ (f a) < σ (f b))
    (late : ∀ w, H.Writes w → ∀ r, σ w < σ (f r) → ∃ e, w = f e)
    (hrf : ∀ w l r, H.rf w l r ↔ Gen.Latest H σ w l r)
    (grf : ∀ w l r, G.rf w l r ↔ Gen.Latest G ρ w l r)
    (ok : Answers G) : ∀ y, y ∈ Set.range f → Answered H y := by
  rintro _ ⟨e,rfl⟩
  refine ⟨(same e).wait.mpr (ok.waits e),fun hh hi => ?_⟩
  have h := (same e).reads.mp hh
  have hn := mt (same e).init.mpr hi
  rw [(same e).fp,(same e).rv]
  refine keep (G := G) (H := H) (src := fun w l => G.rf w l e) f space
    (fun u => (same u).fp) (fun u => (same u).wv) ?_ (ok.reads e h hn)
  intro w l
  simp only [hrf,grf]
  exact latest f ord late (fun u => (same u).reads) (fun u => (same u).init)
    (fun u => (same u).writes) (fun u => (same u).fp) e w l

end Embedding

end Lachesis.Exist
