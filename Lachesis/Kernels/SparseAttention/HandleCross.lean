import Kernels.SparseAttention.Grant
import Kernels.GatedDelta.TruthRead

/-! # Warp two sees the grant through its ordered rendezvous -/

namespace Lachesis.SparseAttention.History
open Front Warp Exec

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
    {i j p : Nat} {r : Rec} {a b : H.E} {v : Val} {o : Offer} {ins : Offers}

private theorem allocation (hw : wp u = 2) (hu : ln u = 0)
    (hr : (H.runs u)[j]? = some r)
    (hx : MeetR r (.meet t.1 (wp t) full 3) o ins) (past : H.Past u j) :
    ∃ l z x, l < j ∧ H.X.ev z = .own u (u,l) 4 (.acc ⟨handle u.1,.write .weak x⟩) := by
  have mt := (Loc.meet.inj (H.count hr hx).choose_spec).2.2.2.symm
  obtain ⟨i,le,hc⟩ := H.reserve u hw hr hx past (by omega)
  obtain ⟨l,x,_,hi,_,cnt,hl,node,_⟩ := hc.seek le hr (meet_visible hx)
  have lt : l < j := by rcases hi.lt_or_eq with h|rfl <;> omega
  have good := (H.grant_ok hw hl node (past l lt)).1
  have he := node.2.2.2.1
  rw [he] at good
  obtain ⟨z,hz⟩ := past l lt l le_rfl (p := 4) (q := 0)
    (z := .acc ⟨handle u.1,.write .weak (32*x.pick.num 0)⟩)
    (by rw [own_at hl,he,(Tree.meetRecord_ok good).2.2.2,Tree.allocTail]; dsimp only
        rw [if_pos hu]; rfl)
  exact ⟨l,z,_,lt,hz⟩

private theorem leading {s : Strength (Rd × Wr)}
    (hw : wp u = 2) (hr : (H.runs u)[j]? = some r)
    (hx : MeetR r (.meet t.1 (wp t) full 3) o ins)
    (ha : H.X.ev a = .own u (u,j) p
      (.acc ⟨[.meet t.1 (wp t) full 3],.rmw s .rendezvousArrive none v⟩)) :
    s = .strong (.relaxed,.release) .cta := by
  have mt := (Loc.meet.inj (H.count hr hx).choose_spec).2.2.2.symm
  obtain ⟨i,le,hc⟩ := H.warp_gate hw hr hx (H.past_of ha) mt.ge
  obtain ⟨l,x,_,hi,_,cnt,hl,node,_⟩ := hc.seek le hr (meet_visible hx)
  have eq : x.recd = Tree.meetRecord u 3 119 0 true true [] true x.told := node.2.2.2
  have offer : MeetR x.recd (.meet u.1 (wp u) full 3) ⟨119,0⟩ x.told.ins := by
    rw [eq]; exact ⟨0,0,Tree.meetRecord_offer ..⟩
  obtain rfl := H.once hr hl hx offer (mt.trans cnt.symm)
  obtain ⟨i',q,eh,hq⟩ := H.own ha
  cases eh
  rw [own_at hl,eq] at hq
  unfold Tree.meetRecord at hq
  split at hq
  · rcases p with _|_|p <;> rcases q with _|_|q <;> simp [Tree.met] at hq
    exact hq.2.1.symm
  · rcases p with _|_|p <;> rcases q with _|q <;> simp at hq

theorem warp_grant (hw : wp t = 2)
    (hb : H.X.ev b = .own t (t,i) 1 (.acc ⟨[.meet t.1 (wp t) full 3],
      .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩)) :
    ∃ u : Thread k, ∃ l z x, H.X.ev z = .own u (u,l) 4 (.acc ⟨handle t.1,.write .weak x⟩) ∧
      H.X.BasePath z b := by
  let u : Thread k := (t.1,⟨64,by rw [H.setup.nthreads]; decide⟩)
  have wu : wp u = wp t := by simp [u,wp]; unfold wp at hw; omega
  have single : d.paired = false := by rw [H.setup.program]; rfl
  have mask : ∀ q : Fin 32, full.testBit q = true := by decide
  have wait := hb
  rw [← H.setup.peers t] at wait
  obtain ⟨z,hz,hrf,a,⟨j,p,s,y,ha,q,o,ins,hm⟩,hco⟩ :=
    Warp.joined (.unpaired single) H.issued.1 H.graph H.covered H.ok wait (u := u) rfl wu (mask _)
  obtain ⟨r,hr,hx⟩ := H.got hm
  obtain rfl := leading (wu.trans hw) hr hx ha
  have path := GatedDelta.ordered' (.unpaired single) H.issued.1 H.graph H.ok ha hb rfl hz hrf hco
  obtain ⟨l,w,x,lt,hw⟩ := allocation (wu.trans hw) (by simp [ln,u]) hr hx (H.past_of ha)
  have first : H.X.CausalPo w a := ⟨H.po hw ha (.inl lt),by simp [allocator,tcgen05,hw],
    .inl (by simp [tcgen05,hw,ha])⟩
  exact ⟨u,l,w,x,hw,first.base.trans path⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.warp_grant
