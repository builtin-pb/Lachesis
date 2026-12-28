import Kernels.FA4SplitContext.W15ElectionRoute

/-! # A ballot or indexed shuffle receives a common word

The identity of the offers comes from the issued history. Completeness
of all 32 entries comes instead from the return of the rendezvous wait.
Even an attempted shuffle from a missing lane would perform that wait. -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Warp Prepare
open Dispatch (Location Record)
open Combine.Control (real)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {m i k j v x d : Nat} {o : Offer} {ins : Offers}
  {s z : State} {r : Record} {op : Instr Reg}

def Earlier (H : History c S p f a) (x m : Nat) :=
  ∀ ⦃t : S.Thread⦄, t.1.val=1 → t.2.1.val=x → t.2.2.val/32=15 → ∀ ⦃n⦄, n < m →
    ∀ ⦃i k j o ins⦄, ownAt H.runs t i k j = some (.meet ((S.prog.env t).meet full n) o ins) →
      ∀ l w, ins l = some w → w.site = o.site

def Offered (H : History c S p f a) (t : S.Thread) (m pc : Nat) (ins : Offers) : Prop :=
  ∃ i o, ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m) ⟨pc,o⟩ ins)

theorem Offered.same {n pc pc' : Nat} {ans : Offers} (a : Offered H t m pc ins) (b : Offered H u n pc' ans)
    (same : t.1.val=u.1.val) (cta : t.2.1.val=u.2.1.val)
    (warp : t.2.2.val/32=u.2.2.val/32) (num : m=n) : ins=ans := by
  obtain ⟨_,_,h⟩ := a
  obtain ⟨_,_,k⟩ := b
  have eq : (S.prog.env t).meet full m = (S.prog.env u).meet full n := by
    rw [History.meet,History.meet,same,cta,warp,num]
  rw [eq] at h
  funext j
  apply Option.ext
  intro w
  rw [H.issued.2.1 _ _ _ _ _ _ _ h j w,H.issued.2.1 _ _ _ _ _ _ _ k j w]

abbrev Acting (t : S.Thread) (s : State) (op : Instr Reg) (v : Nat) (after : Told → Option State) :=
  ∀ (a : Told) (b : Pick), Instr.step (S.prog.env t) s a b op =
    meetStep (S.prog.env t) s op v false a b [] (after a)

theorem Acting.can {after : Told → Option State}
    (A : Acting t s op v after) (msk : op.mask = some (.imm full)) :
    Can (S.prog.env t) s op := by
  refine ⟨.all,.all,?_⟩
  rw [A]
  simp only [meetStep,msk,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,allLanes,↓reduceIte,Option.pure_def]
  exact ⟨_,_,rfl⟩

theorem Acting.result {after : Told → Option State}
    (A : Acting t s op v after) (msk : op.mask = some (.imm full))
    (all : ∀ t, H.Present t) (prior : Earlier H t.2.1.val m)
    (P : Journey H t m i o j s) (earlier : s.meets < m)
    (line : (S.prog.env t).code[s.pc]? = some (none,op))
    (hr : (H.runs t)[j]? = some r) (step : Next (S.prog.env t) s r z) :
    ∃ a : Told, ownAt H.runs t j 0 0 = some (meetEv (S.prog.env t) s full v a.ins) ∧
      (∀ j, ∃ y, a.ins j = some y) ∧
      ∀ y, after a = some y → z = { y.adv with meets := s.meets+1 } := by
  let e := S.prog.env t
  obtain ⟨a,b,h⟩ := took line rfl (real step ((A.can msk).valid line rfl))
  rw [A] at h
  simp only [meetStep,msk,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit (S.prog.env t).lane = true from allLanes _,↓reduceIte,Option.pure_def,
    show full % 2^32 = full from rfl,List.append_nil,Bool.and_true,Option.some.injEq,Prod.mk.injEq] at h
  have hit : ownAt H.runs t j 0 0 = some (meetEv e s full v a.ins) := by
    rw [ownAt,hr,←h.1]
    cases eq : MeetOk s a.ins <;> cases ha : after a <;> rfl
  have ok : MeetOk s a.ins = true := by
    simp only [MeetOk,Offers.all,List.all_eq_true]
    intro l _
    cases q : a.ins l with
    | none => rfl
    | some w => simp [prior P.ht rfl P.hw earlier hit _ w q]
  rw [ok,if_pos rfl] at h
  have wait : ownAt H.runs t j 1 0 = some (.acc ⟨[e.meet full s.meets],
      .read .weak (.wait (.reached (e.peers full))) (a.own 1)⟩) := by
    rw [ownAt,hr,←h.1]
    cases ha : after a <;> rfl
  obtain ⟨_,ev⟩ := all t wait
  change H.X.ev _ = .own t (t,j) 1 (.acc ⟨[(S.prog.env t).meet full s.meets],
    .read .weak (.wait (.reached ((S.prog.env t).peers full))) (a.own 1)⟩) at ev
  rw [(Tile.units H P.ht).1] at ev
  have full_ (l) : ∃ y, a.ins l=some y := by
    obtain ⟨u,_,i,k,_,_,o,ans,_,_,_,lane,_,use⟩ := lane_joined H P.ht ev l
    exact ⟨o,(H.issued.2.1 _ _ _ _ _ _ _ hit l o).mpr ⟨u,i,k,0,ans,use,lane⟩⟩
  refine ⟨a,hit,full_,?_⟩
  intro y hy
  rw [←h.2,hy]
  rfl

end Lachesis.FA4SplitContext.W15.Uniform
