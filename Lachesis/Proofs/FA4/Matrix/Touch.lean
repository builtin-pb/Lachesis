import Proofs.FA4.Matrix.Trace
import Proofs.FA4.Protocol.Trace
import Proofs.Kit.Matrix.Unit

/-!
# Reading an execution's unit events

The execution assigns each unit access to the issue at stage zero of the same record. The two record forms preserve their footprints and operations under this naming.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {e i : E} {n u j : Nat} {r : StepOut Loc}

def mmaIssue (x : Mma) : AsyncOp := .mma x.d (x.m,x.n) x.feeds

def productAccess (c : Nat) (x : Mma) (a : Access Loc E .unit) : Prop :=
  (∃ fp op v, (fp,op) ∈ reads c x ∧ a = ⟨fp,.read .weak (.feed op) v⟩) ∨
  ∃ w, a = ⟨dest c x,.write .weak w⟩

def laneIssue (pc : Nat) : AsyncOp := if laneStore pc then .tcSt else .tcLd

def laneAccess (c t pc : Nat) (a : Access Loc E .unit) : Prop :=
  ∃ j < laneN pc,
    let l : Loc := .cell c (t%128) (laneCol t pc+j)
    if laneStore pc then ∃ n, a = ⟨[l],.write .weak n⟩
    else ∃ v, a = ⟨[l],.read .weak (.feed .tmem) v⟩

def Touch (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (t : Thread ℓ) (p : Point)
    (i e : E) : Prop :=
  Protocol.At f G t p 0 i ∧ ∃ a, G.ev e = .unit i a ∧
    ((multiplyAt ℓ t (f.wins t) p ∧ G.asyncOp i = some (mmaIssue (product (keys ℓ) p)) ∧
      productAccess t.1 (product (keys ℓ) p) a) ∨
    (transferAt ℓ t p ∧ G.asyncOp i = some (laneIssue p.pc) ∧ laneAccess t.1 t.2 p.pc a))

theorem Records.touch {name : E → Name (Thread ℓ) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    {a : Access Loc E .unit} {b : Access Loc Nat .unit}
    (he : G.ev e = .unit i a) (hr : (runs t)[n]? = some r)
    (hb : (r.unit[u]?).bind (·[j]?) = some b) (hi : name i = .own t n 0 u)
    (ha : (⟨a.fp,a.op.mapR name⟩ : Access Loc _ .unit) = ⟨b.fp,b.op.mapR (.unit t n u)⟩)
    (hm : Records ℓ t (f.wins t) (f.pos t n) r) : Touch f G t (f.pos t n) i e := by
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp hb
  have hlt := (List.getElem?_eq_some_iff.mp hr).1
  rcases hm with ⟨ht,h⟩ | ⟨ht,⟨d',s,mt,ho⟩,us',hur,hlen,hj⟩
  · obtain ⟨rfl,hb'⟩ := h.at_unit hu hb
    have hq := Prog.ev_own hn hi (x := .issue (mmaIssue (product (keys ℓ) (f.pos t n))))
      (by rw [ownAt,hr,Option.bind_some,h.1]; rfl)
    refine ⟨⟨n,_,hlt,rfl,hq⟩, a, he, .inl ⟨ht,by simp [Exec.asyncOp,hq],?_⟩⟩
    rcases hb' with ⟨fp,op,v,hfp,rfl⟩ | ⟨-,w,rfl⟩
    · exact .inl ⟨fp,op,v,List.mem_of_getElem? hfp, Access.mapR_read ha⟩
    · exact .inr ⟨w, Access.mapR_write ha⟩
  · rw [hur] at hu
    cases u with
    | succ u => simp at hu
    | zero =>
      obtain rfl : us' = us := Option.some.inj hu
      have hq := Prog.ev_own hn hi (x := .issue (laneIssue (f.pos t n).pc))
        (by rw [ownAt,hr,Option.bind_some,ho]; rfl)
      have lt : j < laneN (f.pos t n).pc := hlen ▸ (List.getElem?_eq_some_iff.mp hb).1
      refine ⟨⟨n,_,hlt,rfl,hq⟩, a, he, .inr ⟨ht,by simp [Exec.asyncOp,hq],j,lt,?_⟩⟩
      specialize hj j lt
      by_cases hs : laneStore (f.pos t n).pc = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      · obtain ⟨w,hw⟩ := hj
        rw [hb] at hw
        cases hw
        exact ⟨w,Access.mapR_write ha⟩
      · obtain ⟨v,hv⟩ := hj
        rw [hb] at hv
        cases hv
        exact ⟨v,Access.mapR_read ha⟩

theorem Touch.edge (h : Touch f G t p i e) : G.IssueEdge i e := by
  obtain ⟨a,he,h⟩ := h.2
  refine ⟨?_,by rw [Exec.issueOf,he]⟩
  rw [Exec.obj_unit he]
  rcases h with ⟨-, -, ⟨_,_,_,-,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨-,-,_, -, h⟩
  · rfl
  · rfl
  · split at h <;> obtain ⟨_,rfl⟩ := h <;> rfl

theorem Touch.writes_num (h : Touch f G t p i e) (hw : G.Writes e) : ∃ n, G.wv e = .num n := by
  obtain ⟨a,he,h⟩ := h.2
  rcases h with ⟨-, -, ⟨_,_,_,-,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨-,-,_, -, h⟩
  · simp [Exec.Writes,Exec.acc?,he,Op.writes] at hw
  · simp [Exec.wv,Exec.acc?,he]
  · split at h <;> obtain ⟨_,rfl⟩ := h
    · simp [Exec.wv,Exec.acc?,he]
    · simp [Exec.Writes,Exec.acc?,he,Op.writes] at hw

end Lachesis.FA4.Matrix
