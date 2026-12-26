import Proofs.Exist.Protection
import Proofs.Exist.Meetings

/-!
# Object states in a serial prefix

The initial value of a reserved word is an object. Every subsequent
writer reads that word alone. We can therefore follow the state back
to the initial write. This works even on prefixes with a wrong update,
where the update leaves the input value unchanged.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} [DecidableEq R] {P : Prog Th Cta Clu L R}
variable [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]

open Lachesis.Real
open Realizable (run_valid byRank)

private theorem Prefix.word (p : Prefix P) (ok : Realizable.Answers p.full)
    (clean : ¬(byRank p.full p.rank).Invalid ∨ p.Intact) (l₀ : L) (loc : Control P l₀)
    (Q : Val → Prop) (obj : ∀ v, Q v → v.obj) (start : Q (P.init l₀))
    (step : ∀ e t i k a u o v, p.full.ev e = .own t (t,i) k (.acc ⟨[l₀],.rmw a u o v⟩) →
      Q v → Q ((u.eval v).getD v))
    (w : Node p.rs) (hw : p.full.Writes w) (hl : p.full.In w l₀) :
    p.full.issueOf w = none ∧ p.full.fp w = [l₀] ∧ Q (p.full.wv w) := by
  have res := (p.fit.control loc).1
  have adm := Gen.admitted (G := byRank p.full p.rank) p.executes (p.serial ok)
  generalize hN : p.rank w = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    obtain ⟨name,hg⟩ := w
    cases name with
    | init l =>
      have eq : l₀ = l := List.mem_singleton.mp hl
      subst l
      exact ⟨rfl,rfl,start⟩
    | unit t i u j =>
      let e : Node p.rs := ⟨_,hg⟩
      change p.full.Writes e at hw
      change p.full.In e l₀ at hl
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
      have hev := Real.ev_unit (P := P) (ρ := p.rank) hg hx
      have hit : l₀ ∈ x.fp := by
        rw [Exec.In,Exec.fp,Prefix.full,hev] at hl
        exact hl
      simp only [unitAt,Option.bind_eq_some_iff] at hx
      obtain ⟨r,hr,bs,hu,hj⟩ := hx
      obtain ⟨_,_,valid⟩ := run_valid (p.run t) (List.mem_of_getElem? hr)
      have writes : x.op.writes := by
        rw [Exec.Writes,Exec.acc?,Prefix.full,hev] at hw
        cases eq : x.op <;> simp [eq,Op.mapR,Op.writes] at hw ⊢
      rcases clean with safe|intact
      case inr => exact (intact _ _ _ hr _
        (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hu,List.mem_of_getElem? hj⟩) writes _ hit loc).elim
      have plain := p.fit.writesOnly valid (List.mem_of_getElem? hu)
        (List.mem_of_getElem? hj) writes hit res
      have only : p.full.WriteOnly e := by
        refine ⟨hw,?_⟩
        intro rd
        apply plain
        rw [Exec.Reads,Exec.acc?,Prefix.full,hev] at rd
        cases eq : x.op <;> simp [eq,Op.mapR,Op.reads] at rd ⊢
      have ni : ¬p.full.IsInit e := by
        rintro ⟨_,_,h⟩
        rw [Prefix.full,hev] at h
        cases h
      obtain ⟨z,hz⟩ := Gen.inits p.executes l₀
      exfalso
      refine no_store (e := e) (p.serial ok) safe hz only ni hl ?_
      intro w hw' hit' lt
      obtain ⟨_,fp,hs⟩ := ih _ (lt_of_lt_of_eq lt hN) w hw' hit' rfl
      exact ⟨fp,obj _ hs⟩
    | own t i k j =>
      let r' : Node p.rs := ⟨_,hg⟩
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
      have hev : p.full.ev r' = .own t (t,i) k x := Real.ev_own hg hx
      change p.full.Writes r' at hw
      change p.full.In r' l₀ at hl
      change p.full.issueOf r' = none ∧ p.full.fp r' = [l₀] ∧ Q (p.full.wv r')
      have ha : ∃ a, x = .acc a := by
        cases x <;> first | exact ⟨_,rfl⟩ | simp [Exec.Writes,Exec.acc?,hev] at hw
      obtain ⟨⟨fp,op⟩,rfl⟩ := ha
      simp only [ownAt,Option.bind_eq_some_iff] at hx
      obtain ⟨r,hr,row,hk,hj⟩ := hx
      obtain ⟨_,_,valid⟩ := run_valid (p.run t) (List.mem_of_getElem? hr)
      obtain ⟨rfl,a,u,o,v,rfl⟩ := p.fit.update valid (fp := fp) (op := op)
        (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hk,List.mem_of_getElem? hj⟩)
        (by simpa [Exec.Writes,Exec.acc?,hev] using hw)
        (by simpa [Exec.In,Exec.fp,hev,Ev.fp] using hl) res
      have read : p.full.Reads r' := by simp [Exec.Reads,Exec.acc?,hev,Op.reads]
      obtain ⟨y,hy⟩ := adm.wf.rf_total r' _ read hl
      have lt : p.rank y < n := lt_of_lt_of_eq hy.2.2.2.2.2.1 hN
      obtain ⟨_,_,hs⟩ := ih _ lt y hy.2.2.2.1 hy.2.2.2.2.1 rfl
      have all : ∀ l, p.full.In r' l → (byRank p.full p.rank).rf y l r' := by
        intro l hm
        obtain rfl : l = l₀ := by simpa [Exec.In,Exec.fp,hev,Ev.fp] using hm
        exact hy
      have hv : p.full.rv r' = p.full.wv y :=
        adm.rv_obj (r := r') (w := y) read all
          ((adm.wf.rv_wf r' read).obj_of (w := y) (l := l₀) hy (obj _ hs))
      have vv : v = p.full.wv y := by simpa [Exec.rv,Exec.acc?,hev,Op.rv?] using hv
      refine ⟨by simp [Exec.issueOf,hev],by simp [Exec.fp,hev,Ev.fp],?_⟩
      simpa only [Exec.wv,hev,Exec.acc?,Op.mapR] using step r' _ _ _ _ _ _ _ hev (vv.symm ▸ hs)

private theorem preserves (u : Upd) (s : List TmemState) :
    ∃ t, (u.eval (.tmem s)).getD (.tmem s) = .tmem t := by
  cases u <;> try exact ⟨_,rfl⟩
  all_goals simp only [Upd.eval]; split <;> exact ⟨_,rfl⟩

theorem Cut.typed (a : Cut P) : Typed P a.memory := by
  intro l hl
  obtain ⟨w,_,hw,here,he,_⟩ := a.snapshot l
  rw [← he]
  have all := a.toPrefix.word a.ok (.inr a.intact) l (.inr (.inr hl)) (fun v => ∃ s, v = .tmem s)
    (by rintro _ ⟨_,rfl⟩; rfl) (a.fit.allocators l hl).1
    (by rintro _ _ _ _ _ u _ _ _ ⟨s,rfl⟩; exact preserves u s)
  exact (all w hw here).2.2

theorem Cut.fresh_value (a : Cut P) {t : Th} (ht : a.Named t) : a.memory (a.slot t) = ([a.slot t],.arrived 0) := by
  obtain ⟨w,_,hw,here,he,_⟩ := a.snapshot (a.slot t)
  rw [← he]
  suffices h : a.full.fp w = [a.slot t] ∧ a.full.wv w = .arrived 0 from Prod.ext h.1 h.2
  refine (a.toPrefix.word a.ok (.inr a.intact) (a.slot t) (.inl ⟨t,_,_,rfl⟩) (fun v => v = .arrived 0)
    (by rintro _ rfl; rfl) (a.fit.fresh t _ _) ?_ w hw here).2
  rintro e _ _ _ _ _ _ _ ev rfl
  obtain ⟨_,_,_,hn,_⟩ := a.executes
  obtain ⟨i,j,_,_,at_⟩ := Prog.own_name hn ev
  obtain ⟨_,_,_,_,eq⟩ := a.fresh t _ _ ht le_rfl _ i _ j _ at_ (List.mem_singleton_self _)
  cases eq
  rfl

private def State : Val → Prop
  | .arrived _ | .tmem _ | .bar _ => True
  | _ => False

private theorem held (u : Upd) (v : Val) (h : State v) : State ((u.eval v).getD v) := by
  cases v <;> try contradiction
  case tmem s =>
    obtain ⟨_,eq⟩ := preserves u s
    rw [eq]
    trivial
  case arrived => cases u <;> trivial
  case bar s =>
    cases u <;> try trivial
    rename_i k x n w
    simp only [Upd.eval]
    cases s.arrive k x n w <;> trivial

/-- If a unit overwrites a control word in an answered prefix, the
write follows an object and the execution is invalid. -/
theorem Prefix.intact_of_valid (p : Prefix P) (ok : Realizable.Answers p.full)
    (clean : ¬(byRank p.full p.rank).Invalid) : p.Intact := by
  intro t i r hr b hb write l hit loc
  have start : State (P.init l) := by
    rcases (p.fit.control loc).2 with h|h|⟨_,h⟩ <;> rw [h] <;> trivial
  have history := p.word ok (.inl clean) l loc State
    (by intro v h; cases v <;> first | rfl | contradiction) start
    (fun _ _ _ _ _ u _ v _ => held u v)
  obtain ⟨bs,hbs,hb⟩ := List.mem_flatten.mp hb
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hbs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  have at_ : unitAt p.rs t i k j = some b := by simp [unitAt,hr,hk,hj]
  have good : Good p.rs (.unit t i k j) := Option.isSome_iff_exists.mpr ⟨_,at_⟩
  let e : Node p.rs := ⟨_,good⟩
  have ev := Real.ev_unit (P := P) (ρ := p.rank) good at_
  have hw : p.full.Writes e := by
    rw [Exec.Writes,Exec.acc?,Prefix.full,ev]
    cases eq : b.op <;> simp [eq,Op.mapR,Op.writes] at write ⊢
  have hl : p.full.In e l := by rw [Exec.In,Exec.fp,Prefix.full,ev]; exact hit
  have bad := (history e hw hl).1
  rw [Exec.issueOf,Prefix.full,ev] at bad
  cases bad

/-- Safety excludes an invalid write in every answered prefix. -/
theorem protection_of_safe (safe : P.Safe) : Protection P := by
  intro p ok
  obtain ⟨_,bound⟩ := safe.1
  have adm := Gen.admitted (G := byRank p.full p.rank) p.executes (p.serial ok)
  have clean : ¬(byRank p.full p.rank).Invalid :=
    fun h => (bound p.rs p.runs.issued _ (byRank p.full p.rank) p.executes adm).2.1 (.inr (.inr (.inr (.inl h))))
  exact p.intact_of_valid ok clean

end Lachesis.Exist
