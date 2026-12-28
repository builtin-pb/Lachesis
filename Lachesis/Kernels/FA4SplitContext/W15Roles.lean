import Kernels.FA4SplitContext.W15Produce
import Kernels.FA4SplitContext.W15Passed

/-! # Roles of the 512 consumers and the elected producer

The two use different visit indices attached to their own records.
Only the hardware full and empty histories connect these indices.
-/

namespace Lachesis.FA4SplitContext.W15.Cycle
open Front Exec Classical
variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread} {x i j k : Nat}
  {H : History c S p f a} {e w z : H.E} {ord : S.Thread → Nat → Nat}
  {seq : Nat → Nat} {turn : Nat → Prop}

def lane (t : S.Thread) := Fin.ofNat 512 t.2.2.val

def member (H : History c S p f a) (e : H.E) : Fin 512 :=
  ((H.X.thOf e).map lane).getD 0

def waiting (H : History c S p f a) (x : Nat) (ord : S.Thread → Nat → Nat)
    (l : Fin 512) (n : Nat) (q : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i odd, t.1.val = 1 ∧ t.2.1.val = x ∧ lane t = l ∧ ord t i = n ∧
    Hearing H t i odd q

def taking (H : History c S p f a) (t : S.Thread) (seq : Nat → Nat) (turn : Nat → Prop)
    (_ : Unit) (n : Nat) (q : H.E) : Prop :=
  ∃ i odd, turn i ∧ seq i = n ∧ Taking H t i odd q

noncomputable def useAt (H : History c S p f a) (x : Nat) (ord : S.Thread → Nat → Nat)
    (seq : Nat → Nat) (e : H.E) : Nat :=
  match H.X.ev e with
  | .own t (_,i) _ _ => if e ∈ arrivals H x true then ord t i else seq i
  | _ => 0

theorem same_lane (H : History c S p f a) (ht : t.1.val = 1) (hu : u.1.val = 1)
    (hx : t.2.1.val = u.2.1.val) (same : lane t = lane u) : t = u := by
  have eq := congrArg Fin.val same
  change t.2.2.val % 512 = u.2.2.val % 512 at eq
  rw [Nat.mod_eq_of_lt (Tile.limits H ht).2,Nat.mod_eq_of_lt (Tile.limits H hu).2] at eq
  exact AllReduce.thread_ext (ht.trans hu.symm) hx eq

theorem receiver (he : e ∈ arrivals H x true) :
    ∃ t : S.Thread, ∃ i, t.1.val = 1 ∧ t.2.1.val = x ∧ Giving H t i e ∧
      member H e = lane t ∧ useAt H x ord seq e = ord t i := by
  obtain ⟨t,i,v,ht,tx,_,ev⟩ := mem_arrivals.mp he
  refine ⟨_,_,ht,tx,⟨v,by rw [tx]; exact ev⟩,?_,?_⟩
  · simp [member,thOf,ev]
  simp [useAt,ev,he]

theorem sender (pick : Chosen S f x t) (he : e ∈ arrivals H x false) :
    ∃ i, Telling H t i e ∧ useAt H x ord seq e = seq i := by
  obtain ⟨u,i,v,hu,ux,who,ev⟩ := mem_arrivals.mp he
  obtain rfl := pick.unique (show Chosen S f x u from ⟨hu,ux,who rfl⟩)
  have notE : e ∉ arrivals H x true := by
    intro h
    obtain ⟨_,_,_,_,_,_,y⟩ := mem_arrivals.mp h
    rw [ev] at y
    cases y
  refine ⟨i,⟨v,by rw [ux]; exact ev⟩,?_⟩
  simp [useAt,ev,notE]

theorem roles_cons (fresh : Fresh H x false z)
    (C : ∀ t : S.Thread, t.1.val = 1 → Consumer H t (ord t)) :
    H.X.Role (arrivals H x true) (capacity true).1 (member H) (useAt H x ord seq)
      (waiting H x ord) z 1 := by
  refine ⟨Fintype.card_fin 512,?_,releases,?_,?_,?_,?_,le_rfl⟩
  · intro e he w hw l n
    obtain ⟨t,i,ht,tx,eg,le,ne⟩ := receiver (ord:=ord) (seq:=seq) he
    obtain ⟨u,j,hu,ux,wg,lw,nw⟩ := receiver (ord:=ord) (seq:=seq) hw
    obtain rfl := same_lane H ht hu (tx.trans ux.symm) (le.symm.trans (l.trans lw))
    exact (C _ ht).single eg wg (ne.symm.trans (n.trans nw))
  · intro e he
    obtain ⟨t,i,ht,tx,eg,le,ne⟩ := receiver (ord:=ord) (seq:=seq) he
    obtain ⟨j,lt,odd,q,heard,at_⟩ := (C t ht).wait eg
    refine ⟨q,⟨t,j,odd,ht,tx,le.symm,at_.trans ne.symm,heard⟩,?_⟩
    obtain ⟨_,hq⟩ := heard
    obtain ⟨_,ev⟩ := eg
    exact CausalPo.ordinary (H.po hq ev (.inl (by omega))) (by simp [tcgen05,hq])
      (by simp [tcgen05,ev])
  · rintro l n q ⟨t,i,odd,ht,tx,lane,eq,heard⟩
    obtain ⟨j,lt,b,w,prev,at_⟩ := (C _ ht).earlier heard eq
    refine ⟨w,⟨t,j,b,ht,tx,lane,at_,prev⟩,?_⟩
    obtain ⟨_,hq⟩ := heard
    obtain ⟨_,hw⟩ := prev
    exact CausalPo.ordinary (H.po hw hq (.inl lt)) (by simp [tcgen05,hw]) (by simp [tcgen05,hq])
  · rintro l n q w ⟨t,i,a,ht,tx,le,eq,heard⟩ ⟨u,j,b,hu,ux,lw,at_,heard'⟩
    obtain rfl := same_lane H ht hu (tx.trans ux.symm) (le.trans lw.symm)
    exact (C _ ht).unique heard heard' (eq.trans at_.symm)
  rintro l n q ⟨t,i,odd,ht,tx,_,eq,heard⟩
  have parity := (C _ ht).parity heard
  obtain ⟨v,ev⟩ := heard
  rw [parity,eq] at ev
  exact ⟨⟨_,_,_,_,_,_,ev⟩,fun _ => by rw [In,In,shared_fp ev,fresh.fp,tx]; rfl,
    by rw [acq,acc?,ev]; rfl⟩

theorem roles_prod (fresh : Fresh H x true z) (pick : Chosen S f x t)
    (P : Producer H t seq turn) :
    H.X.Role (arrivals H x false) (capacity false).1 (fun _ => ()) (useAt H x ord seq)
      (taking H t seq turn) z 0 := by
  refine ⟨Fintype.card_unit,?_,releases,?_,?_,?_,?_,Nat.zero_le _⟩
  · intro e he w hw _ n
    obtain ⟨i,eg,ne⟩ := sender (ord:=ord) (seq:=seq) pick he
    obtain ⟨j,wg,nw⟩ := sender (ord:=ord) (seq:=seq) pick hw
    exact P.single eg wg (ne.symm.trans (n.trans nw))
  · intro e he
    obtain ⟨i,eg,ne⟩ := sender (ord:=ord) (seq:=seq) pick he
    obtain ⟨m,mi,ord,d,stored⟩ := P.issue eg
    obtain ⟨_,j,jm,hj,b,q,take,at_⟩ := P.load stored
    refine ⟨q,⟨j,b,hj,at_.trans (ord.trans ne.symm),take⟩,?_⟩
    obtain ⟨_,hq⟩ := take
    obtain ⟨_,ev⟩ := eg
    exact CausalPo.ordinary (H.po hq ev (.inl (jm.trans mi))) (by simp [tcgen05,hq])
      (by simp [tcgen05,ev])
  · rintro _ n q ⟨i,odd,hi,eq,take⟩
    obtain ⟨j,lt,hj,b,w,prev,at_⟩ := P.earlier hi take eq
    refine ⟨w,⟨j,b,hj,at_,prev⟩,?_⟩
    obtain ⟨_,hq⟩ := take
    obtain ⟨_,hw⟩ := prev
    exact CausalPo.ordinary (H.po hw hq (.inl lt)) (by simp [tcgen05,hw]) (by simp [tcgen05,hq])
  · rintro _ _ _ _ ⟨_,_,hi,eq,take⟩ ⟨_,_,hj,at_,take'⟩
    exact P.unique hi hj take take' (eq.trans at_.symm)
  rintro _ _ q ⟨i,odd,hi,eq,take⟩
  have parity := P.parity hi take
  obtain ⟨v,ev⟩ := take
  rw [parity,eq] at ev
  exact ⟨⟨_,_,_,_,_,_,ev⟩,fun _ => by rw [In,In,shared_fp ev,fresh.fp,pick.2.1]; rfl,
    by rw [acq,acc?,ev]; rfl⟩

end Lachesis.FA4SplitContext.W15.Cycle

#print axioms Lachesis.FA4SplitContext.W15.Cycle.roles_cons
#print axioms Lachesis.FA4SplitContext.W15.Cycle.roles_prod
