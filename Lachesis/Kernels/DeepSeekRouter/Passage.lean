import Kernels.DeepSeekRouter.Boundary
import Kernels.DeepSeekRouter.Refusal
import Kernels.DeepSeekRouter.Reply
import Kernels.DeepSeekRouter.Observed
import Kernels.DeepSeekRouter.Lanes
import Kernels.DeepSeekRouter.Threads

/-! # The last completed meeting

If a lane has made its offer but has not passed its wait, no memory
operation from the following steps has been performed. That lane can
nevertheless answer a peer. -/

namespace Lachesis.Router
open Front Exec Warp

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B} {t : S.Thread}
    {allow : Record → Prop} {r : Record} {l : Location} {o : Offer} {ins : Offers}

structure Frame (H : History g S A B) : Prop where
  together : H.Together
  mode : (∀ t, H.Present t) ∨ ∀ {t : S.Thread} {allow} (P : H.Prefix t allow),
    ∀ l x ins, (H.runs t)[P.cut]? = some (refused l x ins) →
      ¬∃ e, H.X.ev e = .own t (t,P.cut) 0 (.meet l x ins)

theorem Stall.frame (σ : Stall g S A B) : Frame σ.H :=
  ⟨History.together_done σ.hc σ.hl σ.hd σ.ha σ.hi σ.hx σ.hang σ.hp σ.ok,
    .inr fun P => σ.accepts P⟩

theorem Frame.whole (h : ∀ t, H.Present t) : Frame H :=
  ⟨History.together_of_present h,.inl h⟩

namespace History

theorem at_lane (H : History g S A B) {i m sem v} {e : H.E}
    (ev : H.X.ev e = .own t (t,i) 1
      (.acc ⟨[(S.prog.env t).meet full m],.read sem (.wait (.reached ((S.prog.env t).peers full))) v⟩))
    (ho : ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m) o ins))
    (j : Fin 32) :
    ∃ u : S.Thread, ∃ a b sm w x y,
      u.1.val=t.1.val ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=t.2.2.val/32 ∧ u.2.2.val%32=j.val ∧
      H.X.ev a = .own u (u,b) 0
        (.acc ⟨[(S.prog.env t).meet full m],.rmw sm .rendezvousArrive none w⟩) ∧
      ownAt H.runs u b 0 0 = some (.meet ((S.prog.env t).meet full m) x y) ∧ ins j = some x := by
  rw [H.peers] at ev
  obtain ⟨u,a,b,sm,w,x,y,hu,hc,hw,hj,ha,hx⟩ := H.lane_joined ev j
  refine ⟨u,a,b,sm,w,x,y,hu,hc,hw,hj,ha,hx,(H.issued.2.1 t i 0 0 _ _ _ ho j x).mpr
    ⟨u,b,0,0,y,hx,Fin.ext ?_⟩⟩
  simpa [Env.lane,env_tid] using hj

namespace Prefix
variable (P : H.Prefix t allow)

/-- An offer with no returned wait at the cut. -/
structure Waiting (r : Record) : Prop where
  stand : ∃ x ins,
    let l := (S.prog.env t).meet full (P.state P.cut).meets
    Meet.First r l x ins ∧ Meet.Reply (S.prog.env t) r l x ins
  missing : ¬ ∀ ⦃z⦄, ownAt H.runs t P.cut 1 0 = some z →
      ∃ e, H.X.ev e = .own t (t,P.cut) 1 z

def Clear (P : H.Prefix t allow) : Prop :=
  ∀ r, (H.runs t)[P.cut]? = some r → H.Seen t P.cut 0 → P.Waiting r

theorem frontier (F : Frame H) {e : H.E} {i k x}
    (he : H.X.ev e = .own t (t,i) k x) (le : P.cut ≤ i) :
    ∃ r, (H.runs t)[P.cut]? = some r ∧ H.Seen t P.cut 0 := by
  obtain ⟨n,j,key,hm⟩ := H.own he
  obtain rfl : i = n := (Prod.mk.inj key).2
  obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp hm
  refine ⟨_,List.getElem?_eq_getElem (le.trans_lt (List.getElem?_eq_some_iff.mp hr).1),?_⟩
  intro j z hw hz
  by_cases before : P.cut < i ∨ P.cut = i ∧ 0 < k
  · exact H.earlier he before hz
  obtain rfl : i = P.cut := by omega
  obtain rfl : k = 0 := by omega
  exact F.together he hw hz

theorem behind (h : P.Clear) (F : Frame H) {e : H.E} {i k x}
    (he : H.X.ev e = .own t (t,i) k x) (le : P.cut ≤ i) :
    i = P.cut ∧ k = 0 ∧ ∃ r, (H.runs t)[P.cut]? = some r ∧ P.Waiting r := by
  obtain ⟨r,hr,seen⟩ := P.frontier F he le
  have wait := h _ hr seen
  suffices i = P.cut ∧ k = 0 from ⟨this.1,this.2,r,hr,wait⟩
  obtain ⟨x',ins',_,rep⟩ := wait.stand
  by_contra miss
  apply wait.missing
  intro y hy
  by_cases lt : P.cut < i ∨ P.cut = i ∧ 1 < k
  · exact H.earlier he lt hy
  obtain rfl : i = P.cut := by omega
  obtain rfl : k = 1 := by omega
  obtain ⟨n,j,key,hm⟩ := H.own he
  obtain rfl : P.cut = n := (Prod.mk.inj key).2
  obtain ⟨s,v,hv⟩ := rep.wait
  rw [ownAt,hr,Option.bind_some,hv,Option.bind_some] at hm hy
  obtain _|j := j
  · cases hm.symm.trans hy; exact ⟨_,he⟩
  · simp at hm

theorem whole (h : P.Clear) (present : H.Present t) : P.cut = (H.runs t).length := by
  apply P.le.eq_or_lt.resolve_right
  intro short
  exact (h _ (List.getElem?_eq_getElem short) (fun _ _ _ hm => present hm)).missing
    (fun _ hm => present hm)

theorem aligned_of_present (h : P.Clear) (present : H.Present t) : P.Aligned := by
  refine ⟨P.whole h,?_⟩
  intro e i k x he
  obtain ⟨n,j,key,hm⟩ := H.own he
  obtain rfl : i = n := (Prod.mk.inj key).2
  obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp hm
  rw [P.whole h present]
  exact (List.getElem?_eq_some_iff.mp hr).1

theorem before (h : P.Clear) (F : Frame H) {e : H.E} {i k x}
    (he : H.X.ev e = .own t (t,i) k x)
    (other : ∀ l o ins, x ≠ .meet l o ins)
    (nonarrival : ∀ l sem v, x ≠ .acc ⟨[l],.rmw sem .rendezvousArrive none v⟩) :
    i < P.cut := by
  by_contra! le
  obtain ⟨rfl,rfl,r,hr,w⟩ := P.behind h F he le
  obtain ⟨_,_,_,rep⟩ := w.stand
  obtain ⟨sem,v,hv⟩ := rep.arrive
  obtain ⟨n,j,key,hm⟩ := H.own he
  obtain rfl : P.cut = n := (Prod.mk.inj key).2
  rw [ownAt,hr,Option.bind_some,hv,Option.bind_some] at hm
  rcases j with _|_|j <;> simp at hm
  · exact other _ _ _ hm.symm
  · exact nonarrival _ _ _ hm.symm

end Prefix
end History
end Lachesis.Router
#print axioms Lachesis.Router.History.Prefix.before
