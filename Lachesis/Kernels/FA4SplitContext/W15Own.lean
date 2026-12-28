import Kernels.FA4SplitContext.W15Send
import Kernels.FA4SplitContext.W15Word

/-! # The publisher's own read

The elected lane observes the word it stored, by program order alone.
Even in a malformed suffix a later write cannot be its source. Thus
the entire visible portion of this lane is fixed before we use the
full barrier to reason about readers in other lanes. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec Prepare
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j x b n m k s o : Nat} {z : State}
  {l : Location} {e d w : H.E} {v : Val} {y : Entry Location} {ev : Ev Location}

theorem post_of_later {xs : List (Entry Location)} (P : Combine.Path H t xs z n)
    (he : H.X.ev e = .own t (t,i) k ev) (le : P.pre.length ≤ i) :
    P.post ≠ [] := by
  intro nil
  obtain ⟨_,_,eq,hit⟩ := H.own he
  cases eq
  obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp hit
  have small := (List.getElem?_eq_some_iff.mp hr).1
  rw [P.steps_eq,nil,List.append_nil] at small
  omega

variable (P : Combine.Path H t (Tile.working c p f t b j) z 295)

theorem publication (lead : Chosen S f t.2.1.val t) (g : Marks P i y)
    (lt : key 731 < key y.pc) (he : H.X.ev e = .own t (t,i) k ev) (hs : s < 4) :
    ∃ d m, m < i ∧ Marks P m (Tile.written (Tile.shared t.2.1.val) c.batch) ∧
      H.X.ev d = .own t (t,m) 0
        (.acc ⟨Tile.shared t.2.1.val (2384+4*s) 4,.write .weak (value c s)⟩) := by
  have mem : Tile.written (Tile.shared t.2.1.val) c.batch ∈ Tile.working c p f t b j := by
    simp only [Tile.working,Tile.send,lead.2.2.1,lead.2.2.2,ite_true]
    simp
  obtain ⟨m,before,h,r,ord,hr,shape,_⟩ := earlier g (order ..) mem lt
  have at_ : ownAt H.runs t m 0 s = some
      (.acc ⟨Tile.shared t.2.1.val (2384+4*s) 4,.write .weak (value c s)⟩) := by
    obtain rfl := shape
    rw [ownAt,hr]
    interval_cases s <;> rfl
  obtain ⟨w,hw⟩ := H.earlier he (.inl before) at_
  exact ⟨w,m,before,h,hw⟩

theorem receive (D : Domains H) (lead : Chosen S f t.2.1.val t)
    (hs : s < 4) (he : H.X.ev e = .own u (u,i) k
      (.acc ⟨Tile.shared t.2.1.val (2384+4*s) 4,.read .weak .ret v⟩))
    (hd : H.X.ev d = .own t (t,m) 0
      (.acc ⟨Tile.shared t.2.1.val (2384+4*s) 4,.write .weak (value c s)⟩))
    (cause : H.X.Cause d e)
    (bound : ∀ w l, H.X.rf w l e → ∀ i k a, H.X.ev w = .own t (t,i) k (.acc a) →
      H.X.address w = some 0 → H.X.proxy w = .generic → i ≤ P.pre.length) :
    v = .num (value c s) := by
  have rd : H.X.Reads e := by rw [Exec.Reads,acc?,he]; rfl
  have wr : H.X.Writes d := by rw [Writes,acc?,hd]; rfl
  have ne : d ≠ e := by rintro rfl; rw [he] at hd; cases hd
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,he]; rfl
  rw [← rv]
  apply Router.from_words H.ok rd (shared_fp he) (shared_bits H)
  · change value c s < 2^32
    unfold value
    split
    · exact H.contract.batch_le.trans_lt (by decide)
    decide
  intro w l rf
  obtain ⟨ww,_,hit,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,shared_fp he] at hl
  have ni : ¬H.X.IsInit w := fun init =>
    H.ok.no_read_init rf init wr (by rwa [In,shared_fp hd]) (not_init_own hd) ne cause
  obtain ⟨t',i',k',a',pick,hw,ad,pr,⟨_,weak⟩,raw⟩ := mail_event D.mail (Tile.limits H lead.1).1
    (inside hs hl) ww ni hit
  have write : a'.op.writes = true := by rw [weak]; rfl
  obtain rfl := lead.unique pick
  have eq := (within P lead hw write hs hl raw (bound w l rf i' k' a' hw ad pr)).2
  subst a'
  exact ⟨shared_fp hw,by rw [wv,acc?,hw]; rfl⟩

theorem own_read (D : Domains H) (lead : Chosen S f t.2.1.val t)
    (mark : Marks P P.pre.length (read 736 (Tile.shared t.2.1.val 2392 4) c.batch))
    (he : H.X.ev e = .own t (t,P.pre.length) 0
      (.acc ⟨Tile.shared t.2.1.val 2392 4,.read .weak .ret v⟩)) : v = .num c.batch := by
  obtain ⟨w,m,lt,_,hw⟩ := publication P lead mark (by change 732 < 737; decide) he
    (s:=2) (by decide)
  have cause := H.ok.po_acc_cause (H.po hw he (.inl lt)) hw he
    (by rw [proxy,hw]) (by rw [proxy,he]) (by rw [address,address,hw,he]; rfl)
  refine receive P D lead (s:=2) (by decide) he hw cause ?_
  intro u l rf i k a ev ad pr
  by_contra! later
  exact H.ok.not_cause_rf rf (H.ok.po_acc_cause (H.po he ev (.inl later)) he ev
    (by rw [proxy,he]) pr (by rw [ad,address,he]; rfl))

theorem lead_finished (F : Frame H) (D : Domains H) (lead : Chosen S f t.2.1.val t)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1))
    (hj : j < c.tickets c.batch) (answer : Answer H t.2.1.val j)
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    P.post = [] := by
  by_contra post
  obtain ⟨mark,v,e,he,bad⟩ := delayed F D lead.1 lead.2.2.1 P hb lo hi hj answer post vis
  exact bad (own_read P D lead mark he)

theorem lead_bound (F : Frame H) (D : Domains H) (lead : Chosen S f t.2.1.val t)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1))
    (hj : j < c.tickets c.batch) (answer : Answer H t.2.1.val j)
    (he : H.X.ev e = .own t (t,i) k ev) : i ≤ P.pre.length := by
  by_contra! lt
  exact post_of_later P he lt.le (lead_finished P F D lead hb lo hi hj answer
    (fun _ hr => H.visible_before he lt hr))

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.lead_bound
