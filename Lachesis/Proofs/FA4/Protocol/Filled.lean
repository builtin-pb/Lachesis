import Proofs.FA4.Protocol.Least
import Proofs.FA4.Protocol.Guard

/-!
# The needed seats in a stall

The rank concerns the issuing thread. A stall has done every operation
it has issued. In particular a completion signal has been performed if
its issuing event has been performed.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}}
  {t u : Thread ℓ} {p p' : Point} {s : Site} {m b k j : Nat} {q a : E}
  {w : Word} {rank : E → Nat}

theorem At.restrict (ha : At f G t p k a) (hp : G.RestrictsTo D H)
    (hd : D a) : At f H t p k ⟨a,hd⟩ := by
  obtain ⟨i,x,hi,he,hev⟩ := ha
  exact ⟨i,x,hi,he,hp.own_iff.mpr hev⟩

theorem signal_sub {i : E} {fp : List Loc} {u : Upd} {v : Val} (hp : G.RestrictsTo D H)
    (ha : D a) (hi : D i) (he : G.ev a = .unit i (.signal fp u v)) :
    H.ev ⟨a,ha⟩ = .unit ⟨i,hi⟩ (.signal fp u v) := by
  have h := (hp.1 ⟨a,ha⟩).trans he
  cases hx : H.ev ⟨a,ha⟩ with
  | init | own => simp [hx,Event.mapE] at h
  | unit i' y =>
    obtain ⟨fp',op⟩ := y
    cases op <;> simp [hx,Event.mapE,Access.signal,Op.mapR] at h
    obtain ⟨heq,rfl,rfl,rfl,rfl,rfl⟩ := h
    cases Subtype.ext (show i'.val = (⟨i,hi⟩ : {x // D x}).val from heq)
    rfl

theorem emitted_signal (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hp : G.RestrictsTo D H) (hd : ∀ e, At f G t p 0 e → D e)
    {idx n : Nat} {tx : Int} {v : Val} {op : AsyncOp} {r : StepOut Loc} {i : Nat}
    (hr : (runs t)[i]? = some r) (hpos : f.pos t i = p)
    (hu : (r.unit[0]?).bind (·[idx]?) = some (.signal (mbFp t.1.val b) (.mb n tx) v))
    (ho : r.own[0]? = some [.issue op]) :
    ∃ a e, At f H t p 0 e ∧ H.issueOf a = some e ∧ H.obj a ∧ H.mbUpdate a := by
  have hi : ownAt runs t i 0 0 = some (.issue op) := by rw [ownAt,hr]; simp [ho]
  obtain ⟨a,e,y,hev,he,name,hmap⟩ := hx.unit_event hr hu hi
  have ht : At f G t p 0 e := ⟨i,_,(List.getElem?_eq_some_iff.mp hr).1,hpos,he⟩
  have de := hd _ ht
  have da := hh.2.2.1 a e de (by simp [Exec.issueOf,hev])
  obtain ⟨fp,op'⟩ := y
  cases op' <;> simp [Access.signal,Op.mapR] at hmap
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hmap
  have ha := signal_sub (fp := mbFp t.1.val b) (u := .mb n tx) hp da de hev
  exact ⟨⟨a,da⟩,⟨e,de⟩,ht.restrict hp de,by simp [Exec.issueOf,ha],Exec.obj_unit ha,
    .inl ⟨n,tx,by simp [Exec.upd?,Exec.acc?,ha,Access.signal]⟩⟩

theorem Trace.send (ht : Trace d f) (he : f.reached t p) (hl : Label f t p s)
    (hs : s.sends = some (w,m,j)) (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hp : G.RestrictsTo D H) (hd : ∀ e, At f G t p (arriveStage s) e → D e) :
    ∃ a, SendAt f H t p s a := by
  obtain ⟨i,_,hr,hpos,hrec⟩ := ht.record he hl
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have present : ∀ k, k = arriveStage s → ∀ x, ownAt runs t i k 0 = some x → ∃ e, At f H t p k e := by
    intro k hk x hm
    obtain ⟨e,hev⟩ := hx.own_event hm
    have ht : At f G t p k e := ⟨i,x,hi,hpos,hev⟩
    exact ⟨_,ht.restrict hp (hd _ (hk ▸ ht))⟩
  cases s <;> try contradiction
  case arrive | expect =>
    obtain ⟨_,rfl⟩ := hrec
    exact present 0 rfl _ (by rw [ownAt,hr]; rfl)
  case bar =>
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := hrec
    exact present 2 rfl _ (by rw [ownAt,hr]; rfl)
  case load b m seat =>
    obtain ⟨_,_,v,_,rfl,_⟩ := hrec
    exact emitted_signal (b := b) (idx := 2) (n := 0) (tx := -16384) (v := v) hx hh hp hd hr hpos rfl rfl
  case commit b m =>
    obtain ⟨v,rfl⟩ := hrec
    exact emitted_signal (b := b) (idx := 0) (n := 1) (tx := 0) (v := v) hx hh hp hd hr hpos rfl rfl

theorem Least.filled (h : Least d f G D rank q) (hp : G.RestrictsTo D H)
    (ht : ℓ.nthreads = 512) (hl : Label f t p s)
    (hs : s.returns = some (w,m+1)) (hq : WaitAt f G t p s q) :
    (All f H).Filled (t.1,w) m := by
  intro j hj
  have ht' : t.2.val < 512 := by rw [← ht]; exact t.2.isLt
  obtain ⟨x,hv,hx⟩ := supplies (keys_range ℓ).1 ht' hl hs hj
  obtain ⟨u,p',hc,hf⟩ := Slot.exists_lane f t.1 ht hv
  obtain ⟨s',hl',hs',hr⟩ := hx _ _ _ hf
  rw [← hc] at hl' hr
  change Label f u p' s' at hl'
  have hq' : At f G t p (waitStage s) q := by cases s <;> exact hq
  have he := h.reached hq' hc hl' hr
  obtain ⟨a,ha⟩ := h.trace.send he hl' hs' h.executes h.hang hp (fun a ha => h.done ha (h.ranked ha hq' hc hr))
  exact ⟨a,trivial,u,p',s',hc,hl',hs',ha⟩

end Lachesis.FA4.Protocol
