import Kernels.DeepSeekRouter.Param

/-! # The cut in an issued history

A read of a vector argument has multiple events at one stage. At a suspension the
missing events start with a blocking event or the wait for the preceding grid.
Neither can split a vector of ordinary reads. The same argument recovers the
offer of a warp whose arrival has been seen. -/

namespace Lachesis.Router
open Front Exec

def Witnessed : Ev Location → Prop
  | .meet .. | .acc ⟨_,.read _ .ret _⟩ | .acc ⟨_,.rmw _ _ (some .ret) _⟩ => True
  | _ => False

variable {g : Gate} {S : Launches} {a b : Launched}

namespace History

def Together (H : History g S a b) : Prop :=
  ∀ ⦃e t i k y⦄, H.X.ev e = .own t (t,i) k y → ∀ ⦃j z⦄, Witnessed z →
    ownAt H.runs t i k j = some z → ∃ f, H.X.ev f = .own t (t,i) k z

theorem together_of_present {H : History g S a b} (all : ∀ t, H.Present t) : H.Together :=
  fun _ t _ _ _ _ _ _ _ h => all t h

theorem together_done {runs} {E : Type} {G : Exec _ E} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    (hc : Call g a b) (hl : S.launches = [a,b]) (hd : programs g = [a.d,b.d])
    (ha : S.Admits (programs g)) (hi : S.prog.Runs runs)
    (he : S.prog.Executes runs G) (hang : G.HangAt D R) (hp : G.RestrictsTo D X)
    (hx : X.Admitted) : (done hc hl hd ha hi he hang hp hx).Together := by
  intro e t i k y hy j z hw hz
  change X.ev e = _ at hy
  have ey := hp.own_iff.mp hy
  obtain ⟨f,ef⟩ := he.own_event hz
  have held := hang.2.1.1.1 e.val ⟨_,_,_,_,ey⟩ e.property
  simp only [cluOf,ctaOf,thOf,ey] at held
  have prior (w) (po : G.po w f) : G.po w e.val := by
    obtain ⟨u,r,q,n,m,x,y',hw,hf,h⟩ := po
    cases ef.symm.trans hf
    exact ⟨_,_,_,_,_,_,_,hw,ey,h⟩
  suffices D f from ⟨⟨f,this⟩,hp.own_iff.mpr ef⟩
  by_contra bad
  have miss := (hang.2.1.2 f ⟨_,_,_,_,ef⟩).mp bad
  have bef := hang.before (fun _ _ _ => he.upTo.po_trans)
  rcases miss with ⟨_,w,wait,rfl|po⟩ | ⟨u,thu,other⟩
  · have hb := wait.2.1
    unfold Witnessed at hw
    split at hw <;> simp_all only [blocks,acc?,Op.mapR,Op.blocks,Option.any_some,Option.any_none,
      Bool.false_eq_true]
  · exact wait.1 (bef _ _ e.property (prior w po))
  · simp only [thOf,ef,Option.some.injEq] at thu
    subst u
    rcases other with ⟨_,w,t',wf,ne,rfl|po⟩|⟨no,_⟩
    · unfold Witnessed at hw
      split at hw <;> simp_all only [WaitsFor,IsStart,Event.own.injEq] <;> grind
    · exact (hang.2.1.2 e.val ⟨_,_,_,_,ey⟩ |>.mpr
        (.inr ⟨_,by simp [thOf,ey],.inl ⟨held,w,t',wf,ne,.inr (prior w po)⟩⟩) ) e.property
    · exact no held

variable {H : History g S a b} {t : S.Thread} {allow : Record → Prop}

/-- All ordinary reads and offers in a stage. -/
def Seen (H : History g S a b) (t : S.Thread) (i k : Nat) : Prop :=
  ∀ ⦃j z⦄, Witnessed z → ownAt H.runs t i k j = some z →
    ∃ f, H.X.ev f = .own t (t,i) k z

namespace Prefix
variable (P : H.Prefix t allow)

theorem supplied_at {r : Record} (hr : (H.runs t)[P.cut]? = some r) (seen : H.Seen t P.cut 0) :
    Supplied (S := S) t.1 r := by
  rintro j p o n v h _ rfl
  obtain ⟨e,he⟩ := seen (j := 0)
    (z := .acc ⟨paramBytes (S := S) t.1 p o n,.read .weak .ret v⟩) trivial
    (by rw [ownAt,hr]; rfl)
  exact H.param_load h he

theorem aligned (same : H.Together)
    (ok : ∀ r, (H.runs t)[P.cut]? = some r → H.Seen t P.cut 0 →
      Supplied (S := S) t.1 r → (∀ l x ins, r ≠ refused l x ins) ∧ allow r) :
    P.Aligned := by
  have step (lt : P.cut < (H.runs t).length) (seen : H.Seen t P.cut 0) : False := by
    have hr := List.getElem?_eq_getElem lt
    have supplied := P.supplied_at hr seen
    exact P.short _ hr ⟨supplied,ok _ hr seen supplied⟩
  constructor
  · intro present
    exact P.le.eq_or_lt.resolve_right fun lt => step lt (fun _ _ _ h => present h)
  intro e i k x he
  obtain ⟨m,j,key,hm⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj key).2
  obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp hm
  by_contra! le
  apply step (le.trans_lt (List.getElem?_eq_some_iff.mp hr).1)
  intro j z hw hz
  by_cases before : P.cut < i ∨ P.cut = i ∧ 0 < k
  · exact H.earlier he before hz
  obtain rfl : i = P.cut := by omega
  obtain rfl : k = 0 := by omega
  exact same he hw hz

end Prefix
end History
end Lachesis.Router
#print axioms Lachesis.Router.History.Prefix.aligned
