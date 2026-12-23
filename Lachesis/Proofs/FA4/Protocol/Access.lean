import Proofs.FA4.Protocol.Signals

/-!
# Accesses on the protocol words

All updates and queries on a word are strong, generic accesses in the
same CTA. This includes both the commit's arrival and the load's credit.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {s : Site} {i k b m j c : Nat} {a a' q : E}
  {r : StepOut Loc} {w : Word}

structure OnWord (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Nat) (w : Word) (a : E) : Prop where
  fp : G.fp a = w.fp c
  cta : G.ctaOf a = c
  proxy : G.proxy a = .generic
  strong : G.strong a

theorem OnWord.same (ha : OnWord G c w a) (hb : OnWord G c w a') : G.SameFp a a' :=
  fun l => by simp [Exec.In,ha.fp,hb.fp]

theorem OnWord.moral (ha : OnWord G c w a) (hb : OnWord G c w a') : G.MorallyStrong a a' := by
  exact ⟨.inr ⟨.of_cta (ha.cta.trans hb.cta.symm) ha.strong, .of_cta (hb.cta.trans ha.cta.symm) hb.strong⟩,
    ha.proxy.trans hb.proxy.symm,fun _ _ => ⟨ha.same hb,by simp⟩⟩

theorem OnWord.own (hx : (ℓ.prog d).ExecutesUpTo runs G) {op : Op Empty .thread}
    (he : G.ev a = .own t (t,i) k (.acc ⟨w.fp t.1.val,op⟩)) (hs : op.scope?.isSome) :
    OnWord G t.1.val w a := by
  refine ⟨by simp [Exec.fp,he,Ev.fp],hx.own_cta he,Exec.proxy_own he,?_⟩
  cases op with
  | read sc _ _ | write sc _ | rmw sc _ _ _ =>
    cases sc <;> simp [Exec.strong,Exec.scope?,Exec.acc?,he,Op.mapR,Op.scope?] at hs ⊢
  | _ => simp [Op.scope?] at hs

theorem OnWord.signal (hx : (ℓ.prog d).ExecutesUpTo runs G) {u : Upd} {v}
    (hi : At f G t p 0 q)
    (he : G.ev a = .unit q (.signal (mbFp t.1.val b) u v)) (hu : u.obj) :
    OnWord G t.1.val (.mb b) a ∧ Update G a u := by
  obtain ⟨i,x,_,_,hissue⟩ := hi
  refine ⟨⟨by simp [Exec.fp,he,Word.fp,Access.signal],?_,
    by simp [Exec.proxy,he,Access.signal,Op.obj,Op.operand?,hu],
    by simp [Exec.strong,Exec.scope?,Exec.acc?,he,Access.signal,Op.scope?]⟩,
    .unit,.cluster,none,v,by simp [Exec.acc?,he,Access.signal],trivial⟩
  obtain ⟨_,_,_,_,_,hcta,_,_,hhome,_⟩ := hx
  simp only [Exec.ctaOf,Exec.thOf,he,hissue,hcta,hhome,Access.signal]
  cases hf : (mbFp t.1.val b).find? (G.space · = .shared) with
  | none => rfl
  | some l =>
    obtain ⟨_,_,rfl⟩ := Word.in_mb (b := b) (c := t.1.val) (List.mem_of_find?_eq_some hf)
    rfl

theorem UniqueSignal.update {x : Ev Loc} {u : Upd}
    (hs : UniqueSignal r j (mbFp t.1.val b) u) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hr : (runs t)[i]? = some r) (hp : f.pos t i = p) (hk : r.own[0]? = some [x])
    (ha : At f G t p 0 q) (hi : G.issueOf a = some q) (hm : G.mbUpdate a) (hu : u.obj) :
    OnWord G t.1.val (.mb b) a ∧ Update G a u := by
  have hx' := hx
  obtain ⟨name,_,_,hn,_⟩ := hx
  obtain ⟨_,_,hev⟩ := hs.named hx' hr hp hk ha hi hm hn
  exact OnWord.signal hx' ha hev hu

theorem SendAt.update (ha : SendAt f G t p s a) (ht : Trace d f)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hl : Label f t p s) (he : s.sends = some (w,m,j)) :
    OnWord G t.1.val w a ∧ Update G a (w.mode.upd j) := by
  have hs := hl.shape
  obtain ⟨i,r,hr,hp,hrec⟩ := ht.record ha.reached hl
  cases s <;> simp only [Site.sends, Option.some.injEq, Prod.mk.injEq] at he
    <;> first | contradiction | obtain ⟨rfl,rfl,rfl⟩ := he
  case arrive b m' seat =>
    obtain ⟨v,rfl⟩ := hrec
    have h := At.single ha hx hr hp (by rfl)
    rw [hs.2.1]
    exact ⟨.own hx h rfl,.thread,.cta,some .ret,v,by simp [Exec.acc?,h,Mode.upd],trivial⟩
  case expect b m' =>
    obtain ⟨v,rfl⟩ := hrec
    have h := At.single ha hx hr hp (by rfl)
    rw [hs.2]
    exact ⟨.own hx h rfl,.thread,.cta,some .ret,v,by simp [Exec.acc?,h,Mode.upd],trivial⟩
  case load b m' seat =>
    obtain ⟨q,hq,hi,_,hm⟩ := ha
    obtain ⟨hk,hu⟩ := load_signal (b := b) (c := t.1.val) hrec
    have h := hu.update hx hr hp hk hq hi hm rfl
    rw [hs.2.1]
    rcases hs.2.2 with rfl | rfl <;> exact h
  case commit b m' =>
    obtain ⟨q,hq,hi,_,hm⟩ := ha
    obtain ⟨hk,hu⟩ := commit_signal (b := b) (c := t.1.val) hrec
    rw [hs.2]
    exact hu.update hx hr hp hk hq hi hm rfl
  case bar id n wait m' seat =>
    obtain ⟨id',_,_,u,v,hid,rfl,_⟩ := hrec
    have h := At.single ha hx hr hp (by rfl)
    subst id
    rw [hs.2.1]
    have hfp : (Word.bar id'.val).fp t.1.val = [.bar t.1.val id'] := by simp [Word.fp,id'.isLt]
    rw [← hfp] at h
    exact ⟨.own hx h rfl,.thread,.cta,none,u,by simp [Exec.acc?,h,Mode.upd],trivial⟩

end Lachesis.FA4.Protocol
