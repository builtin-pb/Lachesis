import Kernels.Cast.Pipeline.Order
import Proofs.Kit.Protocol.Prefix

/-! # The events an execution holds

An execution of the runs, the events done at a stall and what a cut leaves are parts of one story. A part that holds an
event past a bar holds all its thread did up to the bar. -/

namespace Lachesis.Pipeline
open Front Flow Exec

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}

theorem Layout.full (hx : (ℓ.prog d).Executes runs G) : ∃ name, Layout d runs G name ∧ ∀ n, ((ℓ.prog d).evAt runs n).isSome → ∃ e, name e = n := by
  obtain ⟨name,inj,cov,at_,ro,cta,clu,space,home,-⟩ := hx
  exact ⟨name,⟨inj,at_,ro,cta,clu,space,home⟩,cov⟩

theorem Layout.restrict (P : Layout d runs G name) {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}}
    (hp : G.RestrictsTo D H) : Layout d runs H (fun e => name e.1) := by
  refine ⟨fun x y h => Subtype.ext (P.inj h),fun x => ?_,by rw [hp.2.1,P.ro],by rw [hp.2.2.1,P.cta],by rw [hp.2.2.2.1,P.clu],
    by rw [hp.2.2.2.2.1,P.space],by rw [hp.2.2.2.2.2.1,P.home]⟩
  rw [P.at_,← hp.1 x,Event.mapE_mapE]
  rfl

theorem Part.full (hx : (ℓ.prog d).Executes runs G) (nf : ¬G.Failed) :
    ∃ name, Part d runs G name ∧ ∀ n, ((ℓ.prog d).evAt runs n).isSome → ∃ e, name e = n := by
  obtain ⟨name,P,cov⟩ := Layout.full hx
  exact ⟨name,⟨P,nf,fun _ r hr => hx.quiet nf _ _ (List.mem_of_mem_take hr)⟩,cov⟩

theorem Part.restrict (P : Part d runs G name) {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}}
    (hp : G.RestrictsTo D H) : Part d runs H (fun e => name e.1) := by
  refine ⟨P.toLayout.restrict hp,?_,fun hn => P.prior hn⟩
  rintro ⟨e,t,r,k,he⟩
  exact P.ok ⟨e.1,t,r,k,by rw [← hp.1 e,he]; rfl⟩

/-- If the events before a line are done, their records report no failure. -/
theorem quiet_before (hx : (ℓ.prog d).Executes runs G) {D : E → Prop}
    (nf : ∀ e t r k, D e → G.ev e ≠ .own t r k .fail) {t : Thread ℓ} {i : Nat}
    (done : ∀ {e m k x}, G.ev e = .own t (t,m) k x → m < i → D e) :
    ∀ r ∈ (runs t).take i, r.fails = false := by
  intro r hr
  obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp hr
  have lt : m < i := by simp at hm; exact hm.1
  have row := (List.getElem?_take_of_lt lt (l := runs t)).symm.trans (List.getElem?_eq_getElem hm)
  by_contra bad
  obtain ⟨st,hs,hf⟩ := StepOut.fails_iff.mp (Bool.not_eq_false _ |>.mp bad)
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨e,he⟩ := hx.own_event (show ownAt runs t m k j = some .fail by simp only [ownAt,row,Option.bind_some,hk,hj])
  exact nf _ _ _ _ (done he lt) he

theorem Layout.stall (P : Layout d runs G name) (hx : (ℓ.prog d).Executes runs G)
    {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}} (hh : G.HangAt D)
    (nf : ∀ e t r k, D e → G.ev e ≠ .own t r k .fail) (hp : G.RestrictsTo D H) :
    Part d runs H (fun e => name e.1) := by
  refine ⟨P.restrict hp,?_,?_⟩
  · rintro ⟨e,t,r,k,he⟩
    exact nf e.1 t r k e.2 (by rw [← hp.1 e,he]; rfl)
  · intro e t i k j hn
    have at_ := P.at_ e.1
    rw [show name e.1 = .own t i k j from hn,Prog.evAt] at at_
    obtain ⟨x,ho,-⟩ := Option.map_eq_some_iff.mp at_
    have he := Prog.ev_own P.at_ (e := e.1) hn ho
    exact quiet_before hx nf fun ha lt => hh.before (fun _ _ _ => hx.upTo.po_trans) _ _ e.2 (hx.upTo.order ha he (.inl lt))

namespace Story
variable (S : Story ℓ d runs)

/-- What a part holds: with an object's step, all its thread did before; with any event, the waits of the bars before. -/
structure Whole (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) : Prop where
  prior : ∀ {t p k x e}, S.Own G name t p k x e → G.obj e → G.Reads e → ∀ {i q a} {r : StepOut Loc}, S.Row t i q a r → ∀ {k' j : Nat} {y : Ev Loc},
    q < p ∨ q = p ∧ k' < k → (r.own[k']?).bind (·[j]?) = some y → ∃ e', S.Own G name t q k' y e'
  wait : ∀ {t p k x e}, S.Own G name t p k x e → ∀ {i q} {r : StepOut Loc}, S.Row t i q .bar r → q < p → ∀ {y : Ev Loc},
    (r.own[3]?).bind (·[0]?) = some y → ∃ e', S.Own G name t q 3 y e'

variable {S}

private theorem own_event (P : Part d runs G name) {t : Thread ℓ} {i p : Nat} {a : Act Term} {r : StepOut Loc} (row : S.Row t i p a r)
    {k : Nat} {y : Ev Loc} (h : ∃ e, G.ev e = .own t (t,i) k y) : ∃ e, S.Own G name t p k y e := by
  obtain ⟨e,he⟩ := h
  obtain ⟨n,j,eq,hn,hx⟩ := Prog.own_name P.at_ he
  cases eq
  simp only [ownAt,row.row,Option.bind_some] at hx
  exact ⟨e,row.own P hx hn⟩

theorem whole (P : Part d runs G name) (hx : Protocol.Prefix (ℓ.prog d) runs G) : S.Whole G name where
  prior own ho hr := fun {i q a r} row {k' j y} lt hy => by
    obtain ⟨i₀,_,_,_,row₀,-,-,he⟩ := own
    refine own_event P row (hx.prior he (.inl ⟨ho,hr⟩) ?_ (j' := j) (by simp only [ownAt,row.row,Option.bind_some]; exact hy))
    exact lt.imp (row.before row₀ ·) fun ⟨e,l⟩ => by subst e; exact ⟨(row.same row₀).1,l⟩
  wait {t p k x e} own := fun {i q r} bar lt {y} hy => by
    obtain ⟨i₀,_,_,_,row₀,-,-,he⟩ := own
    obtain ⟨name',-,cov,at_,-⟩ := id hx.events
    obtain ⟨n,j₁,eq,hn,-⟩ := Prog.own_name at_ he
    cases eq
    have row := bar.row
    obtain ⟨mt,v,w,rfl⟩ := bar.record
    have wait : ownAt runs t i 3 0 = some (.acc ⟨[((ℓ.prog d).env t).bar 0],.read (.strong .acquire .cta) (.wait (.past v.phase)) w⟩) := by
      simp only [ownAt,row,Option.bind_some]; rfl
    obtain ⟨b,hb⟩ := cov _ _ _ _ _ hn _ _ _ _ _ (.inl (bar.before row₀ lt)) wait rfl rfl
    have hb := Prog.ev_own at_ hb wait
    cases hy
    exact own_event P bar ⟨b,hb⟩

/-- Past a bar, all that the thread did up to it is there. -/
theorem Whole.past (W : S.Whole G name) {t : Thread ℓ} {p k : Nat} {x : Ev Loc} {e : E} (own : S.Own G name t p k x e)
    {i q : Nat} {r : StepOut Loc} (bar : S.Row t i q .bar r) (lt : q < p) {i' q' : Nat} {a : Act Term} {r' : StepOut Loc} (row : S.Row t i' q' a r')
    (le : q' ≤ q) {k' j : Nat} {y : Ev Loc} (hy : (r'.own[k']?).bind (·[j]?) = some y) : ∃ e', S.Own G name t q' k' y e' := by
  have shape := bar.record
  obtain ⟨mt,v,w,rfl⟩ := shape
  obtain ⟨b,hb⟩ := W.wait own bar lt (by rfl)
  obtain ⟨_,_,_,_,-,-,-,he⟩ := id hb
  have facts : G.obj b ∧ G.Reads b := ⟨by simp [Exec.obj,Exec.acc?,he,Op.mapR,Op.obj,Cond.obj],by simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads]⟩
  by_cases top : q' = q ∧ 3 ≤ k'
  · obtain ⟨rfl,ge⟩ := top
    obtain ⟨-,-,rfl⟩ := bar.same row
    simp only [syncEvs,barEvs,ite_true,List.cons_append,List.nil_append] at hy
    match k', ge, j with
    | 3, _, 0 => cases hy; exact ⟨b,hb⟩
    | 3, _, _+1 => simp at hy
    | _+4, _, _ => simp at hy
  · exact W.prior hb facts.1 facts.2 row (by omega) hy

theorem Whole.kept (W : S.Whole G name) (u : Nat) : S.Kept G name u := by
  intro t p k x e _ own i q r bar lt k x hk hx
  obtain ⟨e',i',j',a,r',row,hx',hn,-⟩ := W.past own bar lt bar le_rfl hx
  obtain ⟨rfl,-,rfl⟩ := bar.same row
  obtain ⟨mt,v,z,rfl⟩ := bar.record
  suffices j' = 0 from ⟨e',by rw [hn,this]⟩
  simp only [syncEvs,barEvs,ite_true,List.cons_append,List.nil_append] at hx'
  match k, hk, j' with
  | 2, _, 0 | 3, _, 0 => rfl
  | 2, _, _+1 | 3, _, _+1 => simp at hx'
  | _+4, _, _ => simp at hx'

/-- An access away from the warp's words is the one event of its line and stage. -/
theorem Own.eq (P : Part d runs G name) {t : Thread ℓ} {p k : Nat} {x y : Ev Loc} {e f : E} (h : S.Own G name t p k x e)
    (h' : S.Own G name t p k y f) (off : ∀ c w m, Loc.meet c w full m ∉ x.fp) : e = f ∧ x = y := by
  obtain ⟨i,j,a,r,row,hx,hn,-⟩ := h
  obtain ⟨i',j',a',r',row',hy,hn',-⟩ := h'
  obtain ⟨rfl,rfl,rfl⟩ := row.same row'
  suffices j = j' by
    subst this
    exact ⟨P.inj (hn.trans hn'.symm),Option.some.inj (hx.symm.trans hy)⟩
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hx
  rw [hs,Option.bind_some] at hy
  suffices st.length ≤ 1 by
    have := (List.getElem?_eq_some_iff.mp hx).1
    have := (List.getElem?_eq_some_iff.mp hy).1
    omega
  have shape := row.record
  have mem := List.mem_of_getElem? hs
  have pair {m : Told} {z : Nat} (h : st ∈ syncEvs ((ℓ.prog d).env t) ((S.tape t).st i) full z false m) : st.length ≤ 1 := by
    simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exfalso
      have := List.mem_of_getElem? hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with rfl|rfl <;> exact off _ _ _ (List.mem_singleton.mpr rfl)
    · exact le_rfl
  cases a <;> simp only [Act.map,Act.Record] at shape
  case bar =>
    obtain ⟨_,_,_,rfl⟩ := shape
    rcases List.mem_append.mp mem with h|h
    · exact pair h
    · simp only [barEvs,ite_true,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> exact le_rfl
  case shuffle => obtain ⟨_,rfl,-⟩ := shape; exact pair mem
  case alu => obtain ⟨rfl,-⟩ := shape; simp at mem
  case load => obtain ⟨_,_,_,-,rfl⟩ := shape; simp at mem; simp [mem]
  case store => obtain ⟨_,_,rfl⟩ := shape; simp at mem; simp [mem]
  case raise => obtain ⟨_,_,_,rfl⟩ := shape; simp at mem; simp [mem]
  case init => obtain ⟨_,_,_,-,rfl⟩ := shape; simp at mem; simp [mem]
  case arrive => obtain ⟨_,_,_,rfl⟩ := shape; simp at mem; simp [mem]
  case wait => obtain ⟨_,_,_,_,rfl⟩ := shape; simp at mem; rcases mem with rfl|rfl <;> simp
  case inval => obtain ⟨_,_,_,rfl⟩ := shape; simp at mem; simp [mem]
  case fill => obtain ⟨_,_,_,_,_,-,-,-,rfl⟩ := shape; simp [tileRec] at mem; simp [mem]
  case drain => obtain ⟨_,_,_,-,-,rfl⟩ := shape; simp [storeRec] at mem; simp [mem]
  all_goals (subst shape; simp at mem; first | done | simp [mem])

theorem Own.thread {t t' : Thread ℓ} {p k p' k' : Nat} {x y : Ev Loc} {e : E} (h : S.Own G name t p k x e)
    (h' : S.Own G name t' p' k' y e) : t = t' ∧ x = y := by
  obtain ⟨_,_,_,_,-,-,-,he⟩ := h
  obtain ⟨_,_,_,_,-,-,-,he'⟩ := h'
  rw [he] at he'
  cases he'
  exact ⟨rfl,rfl⟩

theorem Own.restrict {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) {t : Thread ℓ} {p k : Nat}
    {x : Ev Loc} {e : {e // D e}} : S.Own H (fun e => name e.1) t p k x e ↔ S.Own G name t p k x e.1 := by
  simp only [Own,hp.own_iff]

/-- A part that leaves out no event of a bar keeps them all. -/
theorem Kept.restrict {u : Nat} (keep : S.Kept G name u) (P : Part d runs G name) {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}}
    (hp : G.RestrictsTo D H) (hold : ∀ t p k x e, S.Own G name t p k x e → (∃ c, x.fp = [.bar c 0]) → D e) : S.Kept H (fun e => name e.1) u := by
  intro t p k x e hu own i q r bar lt k x hk hx
  obtain ⟨e',hn⟩ := keep hu ((Own.restrict hp).mp own) bar lt hk hx
  refine ⟨⟨e',hold _ _ _ _ _ (bar.own P hx hn) ⟨t.1,?_⟩⟩,hn⟩
  obtain ⟨mt,v,w,rfl⟩ := bar.record
  simp only [syncEvs,barEvs,ite_true,List.cons_append,List.nil_append] at hx
  match k, hk with
  | 2, _ | 3, _ => cases hx; rfl
  | _+4, _ => simp at hx

/-- **A bar passed was reached by all the block's threads.** -/
theorem Meets.reached {u : Nat} {B : List Nat} (M : S.Meets u B) (P : Part d runs G name) (keep : S.Kept G name u) (ad : G.Admitted)
    {t t' : Thread ℓ} {q k : Nat} {y : Ev Loc} {f : E} (h' : S.Own G name t' q k y f) (hu : t.1.val = u) (hu' : t'.1.val = u)
    {β : Nat} (hβ : β ∈ B) (gt : β < q) : ∃ i r x a, S.Row t i β .bar r ∧ S.Own G name t β 2 x a ∧ G.obj a ∧ G.Reads a := by
  have word := M.word P keep (hu ▸ t.1.isLt)
  obtain ⟨_,_,_,_,row',-,-,-⟩ := id h'
  obtain ⟨j',-,r',bar⟩ := row'.ran ((M.lines t' hu' β).mpr hβ) gt
  obtain ⟨mt,v,w,rfl⟩ := bar.record
  have home : ((ℓ.prog d).env t').bar = .bar t'.1 := rfl
  obtain ⟨a',ha'⟩ := keep hu' h' bar gt (show 2 ≤ 2 from le_rfl) rfl
  obtain ⟨b,hb⟩ := keep hu' h' bar gt (show 2 ≤ 3 by decide) rfl
  have ea := bar.own P (k := 2) (j := 0) rfl ha'
  have eb := bar.own P (k := 3) (j := 0) rfl hb
  obtain ⟨_,_,_,_,-,-,-,va⟩ := id ea
  obtain ⟨_,_,_,_,-,-,-,vb⟩ := id eb
  rw [home,hu'] at va vb
  have arr : G.Arrives (.bar u 0) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight ((ℓ.prog d).env t')) t' a' := ⟨_,_,v,va⟩
  have wait : G.WaitsOn (.bar u 0) (S.round name B a') t' b := by
    rw [← word.phase ad arr]
    have : G.rv a' = v := by simp [Exec.rv,Exec.acc?,va]
    exact this ▸ ⟨_,_,_,vb⟩
  obtain ⟨a,ha,same⟩ := word.arrived ad wait t (by rw [P.cta]; exact hu)
  obtain ⟨p',i,r,mt',v',w',-,row,rfl,hn⟩ := arrival_row (S := S) P ha
  have eq : p' = β := rank_inj M.up ((M.lines t hu p').mp row.act) hβ (by
    unfold Story.round at same
    rw [row.lineOf hn,bar.lineOf ha'] at same; exact same)
  subst eq
  have own := row.own P (k := 2) (j := 0) rfl hn
  obtain ⟨_,_,_,_,-,-,-,vo⟩ := id own
  exact ⟨i,_,_,a,row,own,by simp [Exec.obj,Exec.acc?,vo,Op.mapR,Op.obj,Upd.obj],by simp [Exec.Reads,Exec.acc?,vo,Op.mapR,Op.reads]⟩

end Story
end Lachesis.Pipeline
