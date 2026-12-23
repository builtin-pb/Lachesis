import Proofs.Snapshot.Fp8Cast.Pipeline.Bars
import Proofs.Kit.Commit

/-! # What comes before what

An asynchronous copy has two ends: it starts at its issue, and is over at the event that reports it, its completion on
an mbarrier or a `wait_group`. An access precedes another when a path of program order and barriers leads from the end
of the one to the start of the other, with a proxy fence on it from a thread's access to a copy's. -/

namespace Lachesis.Exec
variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {x y f i s : E}

/-- A copy's access is over where its completion is reported, for every thread the report reaches. A `.read` wait is no
such report. -/
theorem landed (bulk : G.IsBulk x) (px : G.proxy x = .async) (over : G.CompletedBy x s)
    (whole : ∀ t r k n, G.ev s ≠ .own t r k (.asyncWait (.groupRead n))) (path : G.BasePath s y)
    (py : G.proxy y = .generic) : G.Cause x y := by
  have ne : x ≠ y := by rintro rfl; rw [px] at py; cases py
  exact .inl (.cross ne over.reach (.inr (.inr (.inr ⟨px,bulk,over,whole⟩))) (.inl py) path)

/-- A proxy fence crosses an asynchronous access. -/
theorem ProxyFence.async (h : G.ProxyFence f f x) : G.proxy x = .async := by
  obtain ⟨-,h⟩ := h
  split at h <;> first | exact h.2.1 | exact h.1 | exact h.2 | (rename_i h1 h2; rw [h1] at h2; cases h2) | exact h.elim

/-- A copy's access comes before a thread's past any report of it and a proxy fence that covers it. -/
theorem shielded (py : G.proxy y = .generic) (over : G.CompletedBy x s) (path : G.BasePath s f) (cover : G.ProxyFence f f x) (go : G.BasePath f y) : G.Cause x y := by
  have ne : x ≠ y := by rintro rfl; rw [cover.async] at py; cases py
  exact .inl (.cross ne (over.reach.path path) (.inr (.inl cover)) (.inl py) go)

/-- A thread's access precedes a copy issued past a proxy fence that covers it. -/
theorem fenced (px : G.proxy x = .generic) (cover : G.ProxyFence f f y) (path : G.BasePath x f) (go : G.BasePath f i)
    (start : G.IssueEdge i y) : G.Cause x y := by
  have ne : x ≠ y := by rintro rfl; rw [cover.async] at px; cases px
  exact .inl (.cross ne path.reach (.inl px) (.inr cover) (go.trans start.base))

/-- A copy over precedes one issued later, in one block. -/
theorem follows (px : G.proxy x = .async) (py : G.proxy y = .async) (over : G.CompletedBy x s) (go : G.BasePath s i)
    (start : G.IssueEdge i y) (ne : x ≠ y) (one : G.ctaOf x = G.ctaOf y) : G.Cause x y :=
  exit_cause over.reach go start ne (px.trans py.symm) (.inr one)

end Lachesis.Exec

namespace Lachesis.Pipeline
open Front Flow Exec

namespace Act
variable {L : Type} {e : Env Nat L} {s : State} {y : Nat} {r : StepOut L}

/-- No line of `tcgen05`, whose program order causality counts apart. -/
def plain {X : Type} : Act X → Bool
  | fence .tcBefore | fence .tcAfter | settle (.tc _) => false
  | _ => true

private def plainEv (x : Ev L) : Bool := match x with
  | .issue c => !c.tcgen05
  | .asyncWait (.tc _) | .fence .tcBefore | .fence .tcAfter => false
  | .acc ⟨_,.rmw _ u _ _⟩ => !(u matches .alloc .. | .dealloc .. | .relinquish)
  | _ => true

private theorem own_plain {a : Act Nat} (h : a.Record e s y r) (pl : a.plain = true) : ∀ st ∈ r.own, ∀ x ∈ st, plainEv x = true := by
  cases a <;> simp only [Record] at h
  case bar => obtain ⟨_,_,_,rfl⟩ := h; simp [syncEvs,barEvs,meetEv,plainEv]
  case shuffle => obtain ⟨mt,rfl,-⟩ := h; simp [syncEvs,meetEv,plainEv]
  case alu => obtain ⟨rfl,-⟩ := h; simp
  case load => obtain ⟨fp,v,hb,-,rfl⟩ := h; simp [plainEv]
  case store => obtain ⟨fp,hb,rfl⟩ := h; simp [plainEv]
  case raise => obtain ⟨fp,v,hb,rfl⟩ := h; simp [plainEv]
  case init => obtain ⟨fp,c,hb,-,rfl⟩ := h; simp [plainEv]
  case arrive => obtain ⟨fp,v,hb,rfl⟩ := h; simp [plainEv]
  case wait => obtain ⟨fp,v,w,hb,rfl⟩ := h; simp [plainEv]
  case inval => obtain ⟨fp,v,hb,rfl⟩ := h; simp [plainEv]
  case fill => obtain ⟨_,_,_,_,_,-,-,-,rfl⟩ := h; simp only [tileRec,List.mem_singleton,forall_eq]; rfl
  case drain => obtain ⟨_,_,_,-,-,rfl⟩ := h; simp only [storeRec,List.mem_singleton,forall_eq]; rfl
  case fence f => subst h; cases f <;> simp_all [plainEv,plain]
  case settle w => subst h; cases w <;> simp_all [plainEv,plain]
  all_goals subst h; simp [plainEv]

private theorem plain_map {X Y : Type} (f : X → Y) (a : Act X) : (a.map f).plain = a.plain := by
  cases a <;> first | rfl | (rename_i z; cases z <;> rfl)

end Act

namespace Story
variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc} {S : Story ℓ d runs}
  {t t' : Thread ℓ} {j k p q : Nat} {x y : Ev Loc} {e f : E} {u : Nat} {B : List Nat}

/-- No thread runs a `tcgen05` instruction. -/
def Plain (S : Story ℓ d runs) : Prop := ∀ t p a, (p,a) ∈ S.w t → a.plain = true

theorem Own.ordinary (pl : S.Plain) (h : S.Own G name t p k x e) : G.tcgen05 e = false := by
  obtain ⟨i,j,a,r,row,hx,-,he⟩ := h
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hx
  have := Act.own_plain row.record ((Act.plain_map _ _).trans (pl t p a row.act)) _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx)
  unfold Act.plainEv at this
  unfold Exec.tcgen05
  rw [he]
  split at this <;> first | (simp_all; done) | (simp_all; exact this)

/-- Line `p` of one thread is over before line `q` of another of its block: in one thread, or with a bar between. -/
def Sooner (B : List Nat) (t t' : Thread ℓ) (p q : Nat) : Prop := t = t' ∧ p < q ∨ ∃ β ∈ B, p < β ∧ β < q

/-- **Earlier lines come before later ones**, in one thread or past a bar. -/
theorem Meets.path (M : S.Meets u B) (P : Part d runs G name) (keep : S.Kept G name u) (pl : S.Plain)
    (ad : G.Admitted) (h : S.Own G name t p k x e) (h' : S.Own G name t' q j y f) (hu : t.1.val = u) (hu' : t'.1.val = u)
    (sep : Sooner B t t' p q) : G.BasePath e f := by
  rcases sep with ⟨rfl,lt⟩|⟨β,hβ,lt,gt⟩
  · exact (CausalPo.ordinary (h.po P h' (.inl lt)) (h.ordinary pl) (h'.ordinary pl)).base
  · exact M.cut P keep ad h h' hu hu' hβ lt gt (h.ordinary pl) (h'.ordinary pl)

end Story
end Lachesis.Pipeline
