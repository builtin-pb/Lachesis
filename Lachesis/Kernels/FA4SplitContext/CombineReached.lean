import Kernels.FA4SplitContext.CombineOrdinal

/-! # Arrivals seen at a cut

All even ranks belong to warp meetings. The CTA wait of a barrier has
the next odd rank, after its warp wait but before the next meeting. -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {i j b k m n N M pc : Nat} {z : State}
  {xs : List (Entry Location)} {x : Entry Location} {P : Path H t xs z n}
  {r : Record}

def Arrived (H : History c S p f a) (t : S.Thread) (m k : Nat) :=
  ∃ i pc v, (H.runs t)[i]? = some (Dispatch.barrier (S:=S) t m pc v) ∧
    H.Posted t i 2 ∧ H.barIndex t i = k

def Reached (H : History c S p f a) (t : S.Thread) (N M : Nat) :=
  ∀ m < N, (2*m ≤ M → AtWarp H t m) ∧
    (2*m+1 ≤ M → ∀ k, Phase N m k → Arrived H t m k)

theorem Reached.lower (h : Reached H t N M) (le : k ≤ M) : Reached H t N k :=
  fun m hm => ⟨fun low => (h m hm).1 (low.trans le), fun low => (h m hm).2 (low.trans le)⟩

private theorem sent (role : Role H t j x) (one : x.meets = 1)
    (shape : x.shape m r) (reply : x.reply r) :
    ∃ v, (r.own[0]?).bind (·[1]?) = some
      (.acc ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none v⟩) := by
  cases role with
  | log _ _ _ eq | out _ _ eq => subst x; cases one
  | usual role =>
    cases role <;> try exact ((by decide : ¬(0:Nat) = 1) one).elim
    case shfl =>
      obtain ⟨s,u,_,eq,rfl⟩ := exchange_done shape reply
      exact ⟨u.own 0,by rw [←eq]; rfl⟩
    case varied =>
      obtain ⟨v,_,shape⟩ := shape
      obtain ⟨s,u,_,eq,rfl⟩ := offered_done shape reply
      exact ⟨u.own 0,by rw [←eq]; rfl⟩
    case sync =>
      obtain ⟨s,u,_,eq,rfl⟩ := barrier_done shape reply
      exact ⟨u.own 0,by rw [←eq]; rfl⟩

theorem visited (q : Route H t n xs) (F : Frame H) (G : Supply H) (U : H.Units)
    (P : Path H t xs z n)
    (hx : xs[j]? = some x) (one : x.meets = 1) (small : j < P.done.length)
    (post : ∀ k, H.Posted t (P.along.pos j) k) :
    let m := meetings (xs.take j)
    AtWarp H t m ∧ ∀ k, Phase (meetings xs) m k → Arrived H t m k := by
  obtain ⟨r,hr,_,shape,reply⟩ := ran P small hx
  refine ⟨?_,?_⟩
  · obtain ⟨v,hv⟩ := sent (q.role hx) one shape reply
    obtain ⟨e,ev⟩ := post 0 (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full (meetings (xs.take j))],
      .rmw .weak .rendezvousArrive none v⟩) (by rw [ownAt,hr]; exact hv)
    exact ⟨e,_,_,_,_,ev⟩
  intro k phase
  have pt : Point P (P.along.pos j) j := .inl ⟨small,rfl⟩
  obtain ⟨pc,rfl,idx⟩ := q.ordinal F G U pt hx one phase
  obtain ⟨s,u,hs,hm,rfl⟩ := barrier_done shape reply
  exact ⟨_,pc,u,hr.trans (congrArg some (cta_record H q.third s u hs hm)),post 2,idx⟩

theorem before_wait (q : Route H t n xs) (F : Frame H) (G : Supply H) (U : H.Units)
    (pt : Point P i j) (hx : xs[j]? = some x)
    (posted : ∀ h < i, ∀ k, H.Posted t h k)
    (warp : AtWarp H t (meetings (xs.take j)))
    (lim : M ≤ 2*meetings (xs.take j)+1)
    (cta : 2*meetings (xs.take j)+1 ≤ M → ∀ k,
      Phase (meetings xs) (meetings (xs.take j)) k → Arrived H t (meetings (xs.take j)) k) :
    Reached H t (meetings xs) M := by
  intro m hm
  rcases lt_trichotomy m (meetings (xs.take j)) with lt|rfl|gt
  · obtain ⟨j',x',hy,eq,one⟩ := q.lookup hm
    have early : j' < j := by
      rcases lt_trichotomy j' j with h|rfl|h
      · exact h
      · omega
      have := W15.before_meet hx h; omega
    have seen := pt.through le_rfl
    have prior := visited q F G U P hy one (early.trans_le seen.1) (posted _ (seen.2 _ early))
    rw [eq] at prior
    exact ⟨fun _ => prior.1, fun _ => prior.2⟩
  · exact ⟨fun _ => warp,cta⟩
  exact ⟨fun _ => by omega,fun _ => by omega⟩

theorem after_exit (q : Route H t n xs) (F : Frame H) (G : Supply H) (U : H.Units)
    (exit : ∃ r k e, H.X.ev e = .own t r k .exit) : Reached H t (meetings xs) M := by
  obtain ⟨_,_,_,ev⟩ := exit
  obtain ⟨_,⟨P⟩⟩ := q.path
  obtain ⟨pres,last⟩ := H.exit_last ev
  obtain ⟨_,run,final⟩ := (q.certify F G U P).issued pres
  rcases final with ⟨r,y,v⟩|⟨done,_⟩
  · exact (Exited.stuck (last run.issues) r y v).elim
  intro m hm
  obtain ⟨j,x,hx,eq,one⟩ := q.lookup hm
  have small := (List.getElem?_eq_some_iff.mp hx).1
  rw [P.script_eq,done,List.append_nil] at small
  have all := visited q F G U P hx one small (fun _ _ _ h => pres h)
  rw [eq] at all
  exact ⟨fun _ => all.1, fun _ => all.2⟩

end Lachesis.FA4SplitContext.Combine
