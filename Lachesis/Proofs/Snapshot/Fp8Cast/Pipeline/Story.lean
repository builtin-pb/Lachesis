import Proofs.Snapshot.Fp8Cast.Pipeline.Script
import Proofs.Kit.Phased
import Proofs.Kit.Warp.Sites

/-! # The events of scripted threads

A launch whose every thread follows a script. An event of its execution lies at a line of its thread's script, and is
one of the few its act emits there; two events of one thread are in the order of their lines. -/

namespace Lachesis.Pipeline
open Front Flow Exec

abbrev Thread (ℓ : KLaunch) := Fin ℓ.nctas × Fin ℓ.nthreads

/-- `G`'s events are some of the runs' (all of them, or those a stall or a cut leaves), at the positions `name` gives. -/
structure Part {ℓ : KLaunch} (d : KDecoded) (runs : Thread ℓ → List (StepOut Loc)) {E : Type}
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) : Prop where
  inj : Function.Injective name
  at_ : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name)
  ro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2
  cta : G.cta = (ℓ.prog d).cta
  clu : G.clu = (ℓ.prog d).clu
  space : G.space = (ℓ.prog d).space
  home : G.home = (ℓ.prog d).home

/-- Every thread follows a script. -/
structure Story (ℓ : KLaunch) (d : KDecoded) (runs : Thread ℓ → List (StepOut Loc)) where
  fw : forward d.body
  tape : ∀ t : Thread ℓ, Tape ((ℓ.prog d).env t) (runs t)
  ρ : Thread ℓ → Valuation
  w : Thread ℓ → Script Term
  follows : ∀ t, Script.Follows (tape t) (ρ t) (w t)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}

namespace Story
variable (S : Story ℓ d runs) {t t' : Thread ℓ} {i j k p q : Nat} {a : Act Term} {r : StepOut Loc} {x y : Ev Loc} {e f : E}

/-- Record `i` of thread `t` is the act `a` of line `p`. -/
structure Row (t : Thread ℓ) (i p : Nat) (a : Act Term) (r : StepOut Loc) : Prop where
  row : (runs t)[i]? = some r
  line : ((S.tape t).st i).pc = p
  clean : ((S.tape t).st (i+1)).fault = false
  act : (p,a) ∈ S.w t
  record : (a.map (Term.eval (S.ρ t))).Record ((ℓ.prog d).env t) ((S.tape t).st i) (S.ρ t p) r

variable {S}

theorem Row.lt (h : S.Row t i p a r) : i < (runs t).length := (List.getElem?_eq_some_iff.mp h.row).1

theorem Row.before {b : Act Term} {r' : StepOut Loc} (h : S.Row t i p a r) (h' : S.Row t j q b r') (lt : p < q) : i < j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact l
  · subst l; exact absurd (h.line.symm.trans h'.line) lt.ne
  · have := Script.ordered (S.tape t) S.fw l ((S.tape t).live_of_lt h.lt)
    rw [h.line,h'.line] at this
    exact (lt.asymm this).elim

/-- A script has one act a line. -/
theorem act_eq {b : Act Term} (h : (p,a) ∈ S.w t) (h' : (p,b) ∈ S.w t) : a = b := by
  obtain ⟨m,hm,em⟩ := List.mem_iff_getElem.mp h
  obtain ⟨n,hn,en⟩ := List.mem_iff_getElem.mp h'
  have up := List.pairwise_iff_getElem.mp (S.follows t).up
  rcases Nat.lt_trichotomy m n with l|l|l
  · have := up m n hm hn l; rw [em,en] at this; exact this.false.elim
  · subst l; rw [em] at en; exact congrArg Prod.snd en
  · have := up n m hn hm l; rw [em,en] at this; exact this.false.elim

theorem Row.same {b : Act Term} {r' : StepOut Loc} (h : S.Row t i p a r) (h' : S.Row t j p b r') : i = j ∧ a = b ∧ r = r' := by
  obtain rfl := Script.line_inj (S.tape t) S.fw h.lt h'.lt (h.line.trans h'.line.symm)
  exact ⟨rfl,act_eq h.act h'.act,Option.some.inj (h.row.symm.trans h'.row)⟩

variable (S) in
/-- The run has gone past every line of its script below where it stands. -/
theorem ran (act : (p,a) ∈ S.w t) (live : (S.tape t).Live i) (lt : p < ((S.tape t).st i).pc) :
    ∃ j < i, ∃ r, S.Row t j p a r := by
  obtain ⟨j,hj,pc,at_⟩ := (S.follows t).passed act live lt
  have row := List.getElem?_eq_getElem (hj.trans_le live.1)
  have clean := (live.earlier hj).2
  exact ⟨j,hj,_,row,pc,clean,act,at_.record row clean⟩

theorem Row.ran {b : Act Term} (h : S.Row t i p a r) (act : (q,b) ∈ S.w t) (lt : q < p) :
    ∃ j < i, ∃ r, S.Row t j q b r :=
  S.ran act ((S.tape t).live_of_lt h.lt) (by rwa [h.line])

/-! ## Events -/

/-- `e` is the thread's event `x` at stage `k` of line `p`. -/
def Own (S : Story ℓ d runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (t : Thread ℓ) (p k : Nat) (x : Ev Loc) (e : E) : Prop :=
  ∃ i j a r, S.Row t i p a r ∧ (r.own[k]?).bind (·[j]?) = some x ∧ name e = .own t i k j ∧ G.ev e = .own t (t,i) k x

theorem Row.own (P : Part d runs G name) (h : S.Row t i p a r) (hx : (r.own[k]?).bind (·[j]?) = some x)
    (hn : name e = .own t i k j) : S.Own G name t p k x e :=
  ⟨i,j,a,r,h,hx,hn,Prog.ev_own P.at_ hn (by simp only [ownAt,h.row,Option.bind_some]; exact hx)⟩

/-- **An event of a thread** is at its warp's meeting word, or is one its line's act emits. -/
theorem own_cases (S : Story ℓ d runs) (P : Part d runs G name) {s : Thread ℓ × Nat} (he : G.ev e = .own t s k x) :
    (∃ m, x.fp = [.meet t.1 (t.2/32) m]) ∨
      ∃ i j p a r, s = (t,i) ∧ S.Row t i p a r ∧ name e = .own t i k j ∧ (r.own[k]?).bind (·[j]?) = some x := by
  obtain ⟨i,j,rfl,hn,hx⟩ := Prog.own_name P.at_ he
  obtain ⟨r,row,hx⟩ := Option.bind_eq_some_iff.mp hx
  have lt := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨a,mem,at_⟩ := (S.follows t).row lt
  cases hf : ((S.tape t).st (i+1)).fault with
  | true =>
    obtain ⟨-,-,all⟩ := at_.fault row hf
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hx
    exact .inl ⟨_,all _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx)⟩
  | false =>
    have shape := at_.record row hf
    rcases mem with rfl|mem
    · obtain rfl := shape
      simp at hx
    · exact .inr ⟨i,j,_,a,r,rfl,⟨row,rfl,hf,mem,shape⟩,hn,hx⟩

/-- **An event of a unit** is one its issuer's line starts. -/
theorem unit_cases (S : Story ℓ d runs) (P : Part d runs G name) {f : E} {b : Access Loc E .unit} (he : G.ev e = .unit f b) :
    ∃ t i u j p a r b0, S.Row t i p a r ∧ name e = .unit t i u j ∧ name f = .own t i 0 u ∧ (r.unit[u]?).bind (·[j]?) = some b0 ∧
      (⟨b.fp,b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp,b0.op.mapR (.unit t i u)⟩ := by
  obtain ⟨t,i,u,j,r,b0,hn,row,hb,hf,eq⟩ := Prog.unit_name P.at_ he
  have lt := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨a,mem,at_⟩ := (S.follows t).row lt
  have clean : ((S.tape t).st (i+1)).fault = false := by
    cases hf : ((S.tape t).st (i+1)).fault with
    | false => rfl
    | true => obtain ⟨-,none,-⟩ := at_.fault row hf; simp [none] at hb
  have shape := at_.record row clean
  rcases mem with rfl|mem
  · obtain rfl := shape
    simp at hb
  · exact ⟨t,i,u,j,_,a,r,b0,⟨row,rfl,clean,mem,shape⟩,hn,hf,hb,eq⟩

/-- Events of one thread are in program order as their lines, and their stages at one line. -/
theorem Own.po (P : Part d runs G name) {k' p' : Nat} (h : S.Own G name t p k x e) (h' : S.Own G name t p' k' y f)
    (lt : p < p' ∨ p = p' ∧ k < k') : G.po e f := by
  obtain ⟨i,j,a,r,row,-,-,he⟩ := h
  obtain ⟨i',j',a',r',row',-,-,hf⟩ := h'
  refine ⟨t,(t,i),(t,i'),k,k',x,y,he,hf,?_⟩
  rw [P.ro]
  rcases lt with lt|⟨rfl,lt⟩
  · exact .inl ⟨rfl,row.before row' lt⟩
  · exact .inr ⟨by rw [(row.same row').1],lt⟩

theorem Own.cta (P : Part d runs G name) (h : S.Own G name t p k x e) : G.ctaOf e = t.1 := by
  obtain ⟨_,_,_,_,_,_,_,he⟩ := h
  rw [Exec.ctaOf,he]
  simp only [Exec.thOf,he,P.cta]
  rfl

end Story
end Lachesis.Pipeline
