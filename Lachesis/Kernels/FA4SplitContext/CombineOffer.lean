import Kernels.FA4SplitContext.CombineSeat

/-! # Identifying the word offered at each kind of rendezvous -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m pc : Nat} {z : State}
  {es : List (Entry (Option Nat × Loc))} {x : Entry (Option Nat × Loc)}
  {r : StepOut (Option Nat × Loc)} {o : Offer} {ins : Offers}
  {P : Path H t es z n} {values : Nat → Nat}

inductive Meeting (H : History c S p f a) (t : S.Thread) (m pc : Nat) :
    (Nat → Nat) → Entry (Option Nat × Loc) → Prop where
  | barrier0 : Meeting H t m pc (fun _ => 0) (barrier (S.prog.env t) pc)
  | fixed (v) : Meeting H t m pc v (exchange (S.prog.env t) pc v)
  | variableWord (ok) :
      Meeting H t m pc (spoken H t.2.1.val (t.2.2.val/32) m)
        (options (S.prog.env t) pc ok (spoken H t.2.1.val (t.2.2.val/32) m))

private theorem offered_at (hr : (H.runs t)[i]? = some r)
    {q d v} (s : (offered (S.prog.env t) pc v values).shape m r)
    (hit : ownAt H.runs t i k d = some (.meet ((S.prog.env t).meet full q) o ins)) :
    q = m ∧ o = ⟨pc,v⟩ := by
  rw [ownAt,hr] at hit
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp (show (r.own[k]?).bind (·[d]?) =
    some (.meet ((S.prog.env t).meet full q) o ins) from hit)
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  obtain ⟨_,_,hp,hm,h⟩ := s
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,hp,hm,History.meet] at mem <;> exact ⟨mem.1,mem.2.1⟩

theorem Meeting.seat (g : Meeting H t m pc values x) (ht : t.1.val = 2)
    (hx : es[j]? = some x) (hm : meetings (es.take j) = m)
    (ready : Checked P j) (past : Past P j m) : Seat P j m pc values := by
  refine ⟨ready,past,?_⟩
  intro i pt r hr
  have s := pt.shape hx hr
  rw [hm] at s
  cases g with
  | barrier0 =>
    refine ⟨reported_bar s,?_⟩
    intro k d q o ins hit
    rw [ownAt,hr] at hit
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp (show (r.own[k]?).bind (·[d]?) =
      some (.meet ((S.prog.env t).meet full q) o ins) from hit)
    have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
    obtain ⟨_,_,hp,hm',h⟩ := s
    rcases h with rfl|⟨rfl,_⟩ <;>
      simp [StepOut.fail,syncEvs,meetEv,barEvs,hp,hm',History.meet] at mem <;> exact ⟨mem.1,mem.2.1⟩
  | fixed =>
    exact ⟨reported s,fun _ _ _ _ _ hit => offered_at hr s hit⟩
  | variableWord =>
    obtain ⟨v,_,shape⟩ := s
    have head : ∃ ins, ownAt H.runs t i 0 0 =
        some (.meet ((S.prog.env t).meet full m) ⟨pc,v⟩ ins) := by
      obtain ⟨a,u,ha,hy,h⟩ := shape
      rw [← ha,← hy]
      refine ⟨u.ins,?_⟩
      rw [ownAt,hr]
      rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
    obtain ⟨_,head⟩ := head
    have eq : spoken H t.2.1.val (t.2.2.val/32) m (S.prog.env t).lane = v :=
      spoken_eq (H:=H) ht rfl rfl head
    subst v
    exact ⟨reported shape,fun _ _ _ _ _ hit => offered_at hr shape hit⟩

theorem Meeting.advance (g : Meeting H t m pc values x) (F : Frame H) (ht : t.1.val = 2)
    (hx : es[j]? = some x) (s : Seat P j m pc values) (sel : Selected H t m pc values) :
    Checked P (j+1) := by
  refine s.ready.next hx ?_
  intro i r pt hr shape vis
  have answer := reply F ht sel hr (s.offer pt hr).1 vis
  cases g <;> exact answer

end Lachesis.FA4SplitContext.Combine
