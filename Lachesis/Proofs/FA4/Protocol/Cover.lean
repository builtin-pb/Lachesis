import Proofs.FA4.Protocol.Plan

/-!
# Exhaustiveness of the labelled records

Every event on a protocol word is a launch write, initialization, update,
relaxed test or blocking wait. Conversely, no unlabelled mbarrier update
escapes the phase-window argument.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {s : Site} {i k j : Nat} {a b : E}
  {r : StepOut Loc} {x : Ev Loc}

inductive Projection (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (a : E) : Prop
  | initial (h : G.IsInit a)
  | outside (off : ∀ l, G.In a l → OffWord l) (noMb : ¬G.mbUpdate a)
  | fresh {t p b n} (hl : Label f t p (.init b n)) (ha : At f G t p 0 a)
  | update {t p s w m j} (hl : Label f t p s) (hs : s.sends = some (w,m,j)) (ha : SendAt f G t p s a)
  | test {t p b m} (hl : Label f t p (.wait b m)) (ha : At f G t p 0 a)
  | wait {t p s w m} (hl : Label f t p s) (hs : s.returns = some (w,m)) (ha : WaitAt f G t p s a)

private theorem outside_own (he : G.ev a = .own t (t,i) k x) (ho : OtherEv x) : Projection f G a := by
  apply Projection.outside
  · simp only [Exec.In,Exec.fp,he]
    cases x with
    | acc => exact ho.1
    | meet => simpa [Ev.fp,OtherEv] using ho
    | _ => simp [Ev.fp]
  · cases x with
    | acc y =>
      obtain ⟨fp,op⟩ := y
      cases op with
      | rmw _ u _ _ =>
        cases u <;> first
          | exact (ho.2 : False).elim
          | simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he]
      | _ => simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he]
    | _ => simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he]

private theorem outside_unit {y : Access Loc E .unit} {y' : Access Loc Nat .unit}
    {R : Type} {name : E → R} {pos : Nat → R}
    (he : G.ev a = .unit b y)
    (hmap : (⟨y.fp,y.op.mapR name⟩ : Access Loc R .unit) = ⟨y'.fp,y'.op.mapR pos⟩)
    (ho : OtherAccess y') : Projection f G a := by
  obtain ⟨hfp,hmap⟩ := Access.mk.inj hmap
  apply Projection.outside
  · simpa only [Exec.In,Exec.fp,he,hfp] using ho.1
  · obtain ⟨_,op⟩ := y
    obtain ⟨_,op'⟩ := y'
    cases op with
    | rmw _ u _ _ =>
      cases op' with
      | rmw _ u' _ _ =>
        simp [Op.mapR] at hmap
        have hu := hmap.2.1
        subst u'
        cases u <;> first
          | exact (ho.2 : False).elim
          | simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he]
      | _ => simp [Op.mapR] at hmap
    | _ => simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he]

private theorem bar_stage {l : Loc} {n count : Nat} {wait : Bool} {u v : Val}
    {s₀ s₁ : List (Ev Loc)}
    (h : (([s₀,s₁] ++ barEvs l (n, none) 0 count 1 wait u v)[k]?).bind (·[j]?) = some x) :
    x ∈ s₀ ∨ x ∈ s₁ ∨ k = 2 ∨ k = 3 ∧ wait = true := by
  rcases k with _|_|_|_|k
  · exact .inl (List.mem_of_getElem? h)
  · exact .inr (.inl (List.mem_of_getElem? h))
  · exact .inr (.inr (.inl rfl))
  · cases wait <;> simp [barEvs] at h ⊢
  · cases wait <;> simp [barEvs] at h

private theorem project_own (ht : Trace d f) (he : G.ev a = .own t (t,i) k x)
    (hr : (runs t)[i]? = some r) (hget : (r.own[k]?).bind (·[j]?) = some x) :
    Projection f G a := by
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have hrec := ht.records hr
  simp only [role,roleAt] at hrec
  cases hl : siteAt (passes ℓ t.1.val) (keys ℓ) t.2.val (f.wins t) (f.pos t i) with
  | none =>
    rw [hl,Option.map_none] at hrec
    obtain ⟨s,hk,hj⟩ := Option.bind_eq_some_iff.mp hget
    exact outside_own he (hrec.1 _ (List.mem_of_getElem? hk) _ (List.mem_of_getElem? hj))
  | some s =>
    rw [hl,Option.map_some] at hrec
    change Label f t (f.pos t i) s at hl
    cases s with
    | init =>
      obtain ⟨_,_,rfl⟩ := hrec
      obtain ⟨rfl,_,_⟩ := (StepOut.own_one ..).mp hget
      exact .fresh hl ⟨i,x,hi,rfl,he⟩
    | arrive | expect =>
      obtain ⟨_,rfl⟩ := hrec
      obtain ⟨rfl,_,_⟩ := (StepOut.own_one ..).mp hget
      exact .update hl rfl ⟨i,x,hi,rfl,he⟩
    | wait =>
      obtain ⟨_,_,rfl⟩ := hrec
      rcases (StepOut.own_two ..).mp hget with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
      · exact .test hl ⟨i,x,hi,rfl,he⟩
      exact .wait hl rfl ⟨i,x,hi,rfl,he⟩
    | commit =>
      obtain ⟨_,rfl⟩ := hrec
      obtain ⟨_,_,rfl⟩ := (StepOut.own_one ..).mp hget
      exact outside_own he trivial
    | load =>
      obtain ⟨_,_,_,_,rfl,_⟩ := hrec
      obtain ⟨_,_,rfl⟩ := (StepOut.own_one ..).mp hget
      exact outside_own he trivial
    | bar =>
      obtain ⟨_,_,_,_,_,_,rfl,h₀,h₁⟩ := hrec
      rcases bar_stage hget with h|h|rfl|⟨rfl,rfl⟩
      · exact outside_own he (h₀ _ h)
      · exact outside_own he (h₁ _ h)
      · exact .update hl rfl ⟨i,x,hi,rfl,he⟩
      exact .wait hl rfl ⟨i,x,hi,rfl,he⟩
private theorem is_signal {y : Access Loc E .unit}
    {R : Type} {name : E → R} {fp : List Loc} {n : Nat} {tx : Int} {v : Val}
    (he : G.ev a = .unit b y)
    (hmap : (⟨y.fp,y.op.mapR name⟩ : Access Loc R .unit) = .signal fp (.mb n tx) v) :
    G.issueOf a = some b ∧ G.obj a ∧ G.mbUpdate a := by
  obtain ⟨_,op⟩ := y
  cases op <;> simp [Access.signal,Op.mapR] at hmap
  rcases hmap with ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨by simp [Exec.issueOf,he],Exec.obj_unit he,.inl ⟨n,tx,by simp [Exec.upd?,Exec.acc?,he]⟩⟩

private theorem project_unit (hx : (ℓ.prog d).ExecutesUpTo runs G) (ht : Trace d f)
    {y : Access Loc E .unit} (he : G.ev a = .unit b y) : Projection f G a := by
  obtain ⟨name,_,_,hn,_⟩ := hx
  obtain ⟨t,i,u,j,r,y',_,hr,hget,hiss,hmap⟩ := Prog.unit_name hn he
  obtain ⟨xs,hxs,hj⟩ := Option.bind_eq_some_iff.mp hget
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have hrec := ht.records hr
  simp only [role,roleAt] at hrec
  cases hl : siteAt (passes ℓ t.1.val) (keys ℓ) t.2.val (f.wins t) (f.pos t i) with
  | none =>
    rw [hl,Option.map_none] at hrec
    exact outside_unit he hmap (hrec.2 _ (List.mem_of_getElem? hxs) _ (List.mem_of_getElem? hj))
  | some s =>
    rw [hl,Option.map_some] at hrec
    change Label f t (f.pos t i) s at hl
    cases s with
    | init | wait => obtain ⟨_,_,rfl⟩ := hrec; simp at hxs
    | arrive | expect => obtain ⟨_,rfl⟩ := hrec; simp at hxs
    | bar => obtain ⟨_,_,_,_,_,_,rfl,_⟩ := hrec; simp at hxs
    | commit =>
      obtain ⟨v,rfl⟩ := hrec
      cases u with
      | succ u => simp at hxs
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hxs
        subst xs
        have he' : G.ev b = .own t (t,i) 0 (.issue .commit) :=
          Prog.ev_own hn hiss (by rw [ownAt,hr]; rfl)
        cases j with
        | succ j => simp at hj
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
          subst y'
          exact .update hl rfl ⟨b,⟨i,_,hi,rfl,he'⟩,is_signal he hmap⟩
    | load =>
      obtain ⟨a₀,a₁,v,rest,rfl,h₀,h₁,hrest⟩ := hrec
      cases u with
      | succ u => simp at hxs
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hxs
        subst xs
        have he' : G.ev b = .own t (t,i) 0 (.issue .bulkMb) :=
          Prog.ev_own hn hiss (by rw [ownAt,hr]; rfl)
        rcases j with _|_|_|j <;> simp at hj
        · subst y'; exact outside_unit he hmap h₀
        · subst y'; exact outside_unit he hmap h₁
        · subst y'; exact .update hl rfl ⟨b,⟨i,_,hi,rfl,he'⟩,is_signal he hmap⟩
        · exact outside_unit he hmap (hrest _ (List.mem_of_getElem? hj))
theorem Trace.project (ht : Trace d f) (hx : (ℓ.prog d).ExecutesUpTo runs G) (a : E) :
    Projection f G a := by
  cases he : G.ev a with
  | init => exact .initial ⟨_,_,he⟩
  | unit => exact project_unit hx ht he
  | own =>
    obtain ⟨_,_,_,rfl,hr,hget⟩ := hx.own_at he
    exact project_own ht he hr hget

end Lachesis.FA4.Protocol
