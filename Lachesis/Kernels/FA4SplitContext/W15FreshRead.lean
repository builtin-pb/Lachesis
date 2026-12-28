import Kernels.FA4SplitContext.W15Packet

/-! # All four component loads use the same visit

All older stores precede the observed publication by program order.
Any newer one follows the return of this slot by this reader. These are
separate arguments: the latter cannot assume the store has released yet.
-/

namespace Lachesis.FA4SplitContext.W15.Cycle
open Front Exec Classical
variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {i j k n m s : Nat} {d : Packet}
  {H : History c S p f a} {e w z q q' zF zE : H.E} {ord : S.Thread → Nat → Nat}
  {seq : Nat → Nat} {turn : Nat → Prop} {odd : Bool} {v : Val}

theorem read_packet (D : MailOnly H) (R : RingAt H t ord seq turn zF zE)
    (pick : Chosen S f t.2.1.val t) (P : Producer H t seq turn) (C : Consumer H u (ord u))
    (hu : u.1.val = 1) (ux : u.2.1.val = t.2.1.val)
    (heard : Hearing H u i odd q) (stored : Stored H t j d)
    (which : seq j = ord u i) (hs : s < 4)
    (rd : H.X.ev e = .own u (u,i+1) 0
      (.acc ⟨Tile.shared t.2.1.val (2384+4*s) 4,.read .weak .ret v⟩))
    (wr : H.X.ev w = .own t (t,j) 0
      (.acc ⟨Tile.shared t.2.1.val (2384+4*s) 4,.write .weak (d.val s)⟩))
    (cause : H.X.Cause w e) : v = .num (d.val s) := by
  have ne : w ≠ e := by rintro rfl; rw [rd] at wr; cases wr
  have hw : H.X.Writes w := by rw [Writes,acc?,wr]; rfl
  have he : H.X.Reads e := by rw [Reads,acc?,rd]; rfl
  have eq : H.X.rv e = v := by rw [Exec.rv,acc?,rd]; rfl
  rw [← eq]
  apply Router.from_words H.ok he (shared_fp rd) (shared_bits H) ((P.load stored).1.1 s hs)
  intro a l rf
  obtain ⟨wa,_,ha,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,shared_fp rd] at hl
  have hit : H.X.In w l := by rwa [In,shared_fp wr]
  have ni : ¬H.X.IsInit a := fun init => H.ok.no_read_init rf init hw hit
    (not_init_own wr) ne cause
  obtain ⟨t',m,k,y,winner,ev,_,_,write,raw⟩ :=
    mail_event D (Tile.limits H pick.1).1 (inside hs hl) wa ni ha
  obtain rfl := pick.unique winner
  obtain ⟨data,packet⟩ := P.write ev write raw (inside hs hl)
  obtain rfl := packet.wrote ev hs hl raw
  rcases lt_trichotomy m j with lt|rfl|gt
  · have po := H.po ev wr (.inl lt)
    have before := H.ok.po_acc_cause po ev wr (by rw [proxy,ev]) (by rw [proxy,wr])
      (by rw [address,address,ev,wr]; rfl)
    exact (H.ok.no_read_overwritten rf hw hit (H.ok.po_ne po).symm ne cause
      (H.ok.co_of_cause wa hw ⟨_,ha,hit⟩ (H.ok.po_ne po) before)).elim
  · obtain rfl := packet.same stored
    exact ⟨shared_fp ev,by rw [wv,acc?,ev]; rfl⟩
  obtain ⟨le,no⟩ := P.once stored packet gt.le
  have future : ord u i < seq m := by rw [← which]; exact le.lt_of_ne (fun h => gt.ne (no h))
  obtain ⟨_,l,lt,turn',_,_,take,at_⟩ := P.load packet
  rw [← at_] at future
  have path := cleared R P C hu ux heard turn' take future lt rd ev
  exact (H.ok.not_cause_rf rf (H.ok.base_cause path (by rw [proxy,rd]) (by rw [proxy,ev])
    (by rw [address,address,rd,ev]; rfl))).elim

theorem packet (D : MailOnly H) (R : RingAt H t ord seq turn zF zE)
    (pick : Chosen S f t.2.1.val t) (P : Producer H t seq turn) (C : Consumer H u (ord u))
    (hu : u.1.val = 1) (ux : u.2.1.val = t.2.1.val)
    (heard : Hearing H u i odd q) :
    ∃ d : Packet, d.Valid c ∧ ∀ s < 4, ∀ e v, H.X.ev e = .own u (u,i+1) 0
      (.acc ⟨Tile.shared u.2.1.val (2384+4*s) 4,.read .weak .ret v⟩) → v = .num (d.val s) := by
  have wait : waiting H t.2.1.val ord (lane u) (ord u i) q := ⟨u,i,odd,hu,ux,rfl,rfl,heard⟩
  obtain ⟨a,ha,_,tag⟩ := R.arrived_full H.ok wait () le_rfl
  obtain ⟨n,tell,at_⟩ := sender (ord:=ord) (seq:=seq) pick ha
  obtain ⟨j,lt,which,d,stored⟩ := P.issue tell
  refine ⟨d,(P.load stored).1,?_⟩
  intro s hs e v rd
  obtain ⟨_,ev⟩ := tell
  obtain ⟨w,wr⟩ := stored.posted ev lt hs
  rw [ux] at rd
  refine read_packet D R pick P C hu ux heard stored (which.trans (at_.symm.trans tag))
    hs rd wr ?_
  obtain ⟨_,hq⟩ := heard
  have before := CausalPo.ordinary (H.po wr ev (.inl lt)) (by simp [tcgen05,wr]) (by simp [tcgen05,ev])
  have after := CausalPo.ordinary (H.po hq rd (.inl (Nat.lt_succ_self i)))
    (by simp [tcgen05,hq]) (by simp [tcgen05,rd])
  exact H.ok.base_cause (R.fill H.ok ha (k:=lane u) (by rw [tag]; exact wait) before after)
    (by rw [proxy,wr]) (by rw [proxy,rd]) (by rw [address,address,wr,rd]; rfl)

end Lachesis.FA4SplitContext.W15.Cycle

#print axioms Lachesis.FA4SplitContext.W15.Cycle.packet
