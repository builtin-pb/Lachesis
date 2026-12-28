import Kernels.FA4SplitContext.PrepareRanks

/-! # Earlier waits have all their arrivals

Number the warp rendezvous 0, 2, ..., 20. At the two CTA barriers
the CTA wait follows its warp wait at the next odd number. Posted
arrivals suffice here, regardless of whether the wait has returned. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {m n i j k : Nat}
  {x y : Entry Location} {r : StepOut Location} {z : State}

def AtWarp (H : History c S p f a) (t : S.Thread) (m : Nat) : Prop :=
  ∃ a q k s v, H.X.ev a = .own t q k
    (.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩)

def AtBar (H : History c S p f a) (t : S.Thread) (m : Nat) : Prop :=
  ∃ i v, (H.runs t)[i]? = some (Dispatch.barrier (S:=S) t m (site m) v) ∧
    H.Posted t i 0 ∧ H.Posted t i 2

def Reached (H : History c S p f a) (t : S.Thread) (n : Nat) : Prop :=
  ∀ m < 11, (2*m ≤ n → AtWarp H t m) ∧
    (2*m+1 ≤ n → m=2 ∨ m=10 → AtBar H t m)

theorem Reached.lower (h : Reached H t n) (lt : k ≤ n) : Reached H t k :=
  fun m hm => ⟨fun le => (h m hm).1 (le.trans lt),fun le => (h m hm).2 (le.trans lt)⟩

theorem barrier_record (H : History c S p f a) (ht : t.1.val = 0)
    (s : State) (u : Told) (hs : s.pc = site m) (hm : s.meets=m) :
    (⟨syncEvs (S.prog.env t) s full 0 false u ++
      barEvs ((S.prog.env t).bar 0) (0,none) 0 (S.prog.env t).ctaSize 1 true
        (u.own 2) (u.own 3),[]⟩ : StepOut Location) = Dispatch.barrier (S:=S) t m (site m) u := by
  have wt : Lachesis.weight (S.prog.env t) = 1 := by
    unfold Lachesis.weight
    rw [(full_size H ht).2]
    split <;> rfl
  simp only [Dispatch.barrier,Dispatch.rendezvous,syncEvs,meetEv,hs,hm,wt]

theorem visited (ht : t.1.val = 0)
    (hx : x ∈ trace t c p) (role : Role H t m x) (one : x.meets = 1)
    (hr : (H.runs t)[i]? = some r) (shape : x.shape m r) (ok : x.reply r)
    (post : ∀ k, H.Posted t i k) :
    AtWarp H t m ∧ (m=2 ∨ m=10 → AtBar H t m) := by
  constructor
  · have sent : ∃ v, ownAt H.runs t i 0 1 = some
        (.acc ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none v⟩) := by
      rw [ownAt,hr]
      cases role with
      | plain zero => omega
      | shfl eq =>
        subst x
        obtain ⟨s,u,_,e,rfl⟩ := exchange_done shape ok
        exact ⟨u.own 0,by rw [←e]; rfl⟩
      | bar eq =>
        subst x
        obtain ⟨s,u,_,e,rfl⟩ := barrier_done shape ok
        exact ⟨u.own 0,by rw [←e]; rfl⟩
    obtain ⟨v,ev⟩ := sent
    obtain ⟨a,ha⟩ := post 0 ev
    exact ⟨a,_,_,_,_,ha⟩
  intro which
  obtain rfl := at_sync hx (role.pc one) which
  obtain ⟨s,u,hs,hm,rfl⟩ := barrier_done shape ok
  exact ⟨i,u,hr.trans (congrArg some (barrier_record H ht s u hs hm)),post 0,post 2⟩

theorem prior_site (ht : t.1.val = 0) {P : Path H t z} (mark : Marks P i y)
    (vis : ∀ j < i, ∀ k, H.Posted t j k) (hm : m < 11) (lt : site m < y.pc) :
    AtWarp H t m ∧ (m=2 ∨ m=10 → AtBar H t m) := by
  obtain ⟨j,x,hx,num,role,one,pc⟩ := named_offer H ht hm
  have earlier : x.pc < y.pc := pc.symm ▸ lt
  have small : j < P.done.length := by
    obtain ⟨u,hu,where_⟩ := mark
    have := (pc_lt (pc_order ..) hx hu).mpr earlier
    omega
  have done : P.done[j]? = some x := by
    rw [P.script_eq,List.getElem?_append_left small] at hx
    exact hx
  rw [P.script_eq,List.take_append_of_le_length small.le] at num
  have here : Marks P (P.along.pos j) x := ⟨j,hx,.inl ⟨small,rfl⟩⟩
  obtain ⟨r,hr,_,shape,ok⟩ := action P done
  rw [num] at shape
  exact visited ht (List.mem_of_getElem? hx) role one hr shape ok
    (vis _ ((here.pc mark (pc_order ..)).mpr earlier))

theorem reached_exit (F : Frame H) (ht : t.1.val = 0)
    (ex : ∃ q k e, H.X.ev e = .own t q k .exit) (n : Nat) : Reached H t n := by
  obtain ⟨pres,⟨A⟩⟩ := after_exit F ht ex
  intro m hm
  obtain ⟨j,x,hx,num,role,one,pc⟩ := named_offer H ht hm
  obtain ⟨r,hr,shape,ok⟩ := A.visit hx
  rw [Nat.zero_add,num] at shape
  have pass := visited ht (List.mem_of_getElem? hx) role one hr shape ok
    (fun _ _ _ h => pres h)
  exact ⟨fun _ => pass.1,fun _ => pass.2⟩

end Lachesis.FA4SplitContext.Prepare
