import Kernels.MoeDispatch.Exchange.Receipt
import Kernels.MoeDispatch.Prepare.Trace
import Kernels.MoeDispatch.Launch.Lanes
import Kernels.MoeDispatch.Launch.Delivered

/-! # Identifying bank and sender from a single byte

Use the phase read of the very lane that computes the address.
The two banks occupy the eight consecutive words at 40 and at 72. -/

namespace Lachesis.Dispatch.Exchange
open Front Exec Finish

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {t : S.Thread} {i k j x r s b : Nat} {e : H.E}

private theorem match_byte {o a q op}
    (hit : H.X.In e (byte r (At.received x s+b)))
    (ev : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val a o 4,op⟩))
    (ha : a < 8) : a = r ∧ o ≤ At.received x s+b ∧ At.received x s+b < o+4 := by
  rw [In,H.heap_own ev (H.buffers_at t.1 ha).memory] at hit
  obtain ⟨u,hu,eq⟩ := AllReduce.globalBytes.mem.mp hit
  simp only [byte,Prod.mk.injEq,Loc.heap.injEq] at eq
  omega

private theorem match_count {y z a q op}
    (hit : H.X.In e (byte r (At.received x s+b)))
    (ev : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val a (At.received y z) 4,op⟩))
    (ha : a < 8) (hz : z < 8) (hs : s < 8) (hb : b < 4) :
    a = r ∧ z = s ∧ y%2 = x%2 := by
  have h := match_byte hit ev ha
  unfold At.received at h
  omega

private theorem take {q v o}
    (rank : t.1.val%8 = r) (phase : t.1.val/8%6 = 2 ∨ t.1.val/8%6 = 4)
    (ev : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val (t.1.val%8) o 4,.read .weak .ret v⟩)) :
    Taken H (t.1.val/48) r e := by
  refine ⟨t,by simp [thOf,ev],?_,by simp [Plain,tcgen05,issueOf,ev],proxy_own ev⟩
  unfold launch
  omega

private theorem read_bank (T : Traffic D) (K : Clock H) (hr : r < 8) (hs : s < 8) (hb : b < 4)
    (rd : H.X.Reads e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte r (At.received x s+b))) :
    ∃ j, (C.before+j)%2 = x%2 ∧ Taken H j r e := by
  obtain ⟨t,i,k,⟨hk,h⟩|⟨hk,h⟩⟩ := T.reads hr hs hb rd ni hit
  · have rank : t.1.val%8 < 8 := by omega
    have idx : t.1.val = launch (t.1.val/48) 2 (t.1.val%8) := by unfold launch; omega
    cases h with
    | phase _ _ _ _ _ ev =>
      have := match_byte hit ev rank
      unfold At.received at *
      omega
    | clear _ _ _ _ _ _ _ _ _ _ ev => simp [Reads,acc?,ev,Op.reads] at rd
    | count pa p live pos _ ev =>
      have posSlots := (H.contract.valid.step _ (H.contract.bound t.1)).1
      have z := (Nat.div_lt_iff_lt_mul (show 0 < C.slots (t.1.val/48) by omega)).mpr live
      obtain ⟨eq,_,bank⟩ := match_count hit ev rank z hs hb
      rw [sanitize_bank K rank idx live pa p ev (by omega),Nat.mod_mod] at bank
      exact ⟨_,bank,take eq (.inl hk) ev⟩
  have rank : t.1.val%8 < 8 := by omega
  have idx : t.1.val = launch (t.1.val/48) 4 (t.1.val%8) := by unfold launch; omega
  cases h with
  | phase _ _ _ _ _ ev =>
    have := match_byte hit ev rank
    unfold At.received at *
    omega
  | advance _ _ _ _ _ _ ev | send _ _ _ _ _ _ _ _ _ _ _ ev =>
    simp [Reads,acc?,ev,Op.reads] at rd
  | source _ _ staged _ _ _ _ _ _ _ _ ev =>
    have tensor := H.tensor_at t.1 (i:=0) (p:=5) (by rw [hk,Calls.tensors,staged]; rfl)
    rw [In,H.heap_own ev tensor.memory] at hit
    obtain ⟨_,_,eq⟩ := AllReduce.globalBytes.mem.mp hit
    simp only [byte,Prod.mk.injEq,Loc.heap.injEq,localMem] at eq
    omega
  | count pa p staged pos _ _ ev =>
    have posSlots := (H.contract.valid.step _ (H.contract.bound t.1)).1
    have dim := (H.stage_dims t hk).1
    rw [staged] at dim
    have z : t.2.1.val/C.slots (t.1.val/48) < 8 :=
      (Nat.div_lt_iff_lt_mul (show 0 < C.slots (t.1.val/48) by omega)).mpr (by simp at dim; omega)
    obtain ⟨eq,_,bank⟩ := match_count hit ev rank z hs hb
    have past : entry t.1.val+15 < i := by unfold Stage.after at pos; split at pos <;> omega
    rw [staged_bank K rank idx pa p ev past,Nat.mod_mod] at bank
    exact ⟨_,bank,take eq (.inr hk) ev⟩

private theorem copy_bank {hk : t.1.val/8%6 = 1}
    (K : Clock H) (hs : s < 8) (hb : b < 4)
    (hit : H.X.In e (byte r (At.received x s+b)))
    (h : Finish.Access H t (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8))
      (D.plan t hk).last i k e) :
    ∃ j, (C.before+j)%2 = x%2 ∧ Copy D j s r e := by
  have rank : t.1.val%8 < 8 := by omega
  have idx : t.1.val = launch (t.1.val/48) 1 (t.1.val%8) := by unfold launch; omega
  cases h with
  | countPhase _ _ _ _ ev | flagPhase _ _ _ _ ev | done _ _ _ _ ev | sent _ _ _ _ ev
  | poll _ _ _ _ ev =>
    have h := match_byte hit ev rank
    simp only [At.received,At.done,At.sent,At.dispatch] at h
    omega
  | signal lane _ _ _ ev =>
    have h := match_byte hit ev lane
    simp only [At.received,At.dispatch] at h
    omega
  | received lane yes pos stage ev =>
    obtain ⟨rfl,rfl,bank⟩ := match_count hit ev lane rank hs hb
    rw [(D.plan t hk).count_bank K (D.aligned t hk) rank idx lane yes ev (by omega),
      Nat.mod_mod] at bank
    subst i k
    exact ⟨_,bank,t,hk,idx,rfl,yes,_,ev⟩

section
variable (traces : Updates H) (cov : TickCoverage H) (plans : Prepares H)
include traces cov plans

private theorem clear_bank (hs : s < 8) (hb : b < 4) (hk : t.1.val/8%6 = 0)
    (hit : H.X.In e (byte r (At.received x s+b))) (h : Prepare.Access H t i k e) :
    ∃ j, (C.before+j+1)%2 = x%2 ∧ Clear H j s r e := by
  have rank : t.1.val%8 < 8 := by omega
  have idx : t.1.val = launch (t.1.val/48) 0 (t.1.val%8) := by unfold launch; omega
  have lane := (H.prepare_dims t hk).2
  cases h with
  | previous _ _ _ _ _ _ ev | advance _ _ _ _ _ _ ev | done _ _ _ _ _ _ ev
  | sent _ _ _ _ _ ev | phase _ _ _ _ _ ev =>
    have h := match_byte hit ev rank
    simp only [At.received,At.done,At.sent] at h
    omega
  | received pa p pos stage _ ev =>
    obtain ⟨rfl,rfl,bank⟩ := match_count hit ev rank lane hs hb
    have correct := prepare_bank traces cov plans rank idx pa p ev (by omega)
    rw [correct,Nat.mod_mod] at bank
    subst i k
    rw [correct,show At.received ((C.before+t.1.val/48+1)%2) t.2.2.val =
      At.received (C.before+t.1.val/48+1) t.2.2.val by simp [At.received]] at ev
    exact ⟨_,bank,t,idx,rfl,ev,_,pa,_,by rw [p.received]; rfl⟩

private theorem prepared
    (finished : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)
    (aligned : ∀ t : S.Thread, t.1.val/8%6 = 0 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (hj : j < C.count) (hr : r < 8) (hs : s < 8) : ∃ w, Clear H j s r w := by
  obtain ⟨t,it,_,u⟩ := H.contract.lane hj (s:=0) (by decide) hr (x:=0) (u:=s)
    (by change 0 < 1; decide) hs
  have tk : t.1.val/8%6 = 0 := by unfold launch at it; omega
  obtain rfl : t.1.val%8 = r := by unfold launch at it; omega
  subst s
  obtain ⟨P,pa⟩ := aligned t tk
  obtain ⟨p⟩ := Prepare.trace P tk
  obtain ⟨w,ev⟩ := History.Prefix.precedes_exit pa (finished t) p.walk
    (i:=Prepare.joinAt (entry t.1.val) t.2.2.val+18) (b:=0)
    (z:=.acc ⟨heapBytes t.1.val (t.1.val%8) (At.received (1-bank (p.phase.get 0)) t.2.2.val) 4,
      .write .weak (2^32-1)⟩)
    (by omega) (fun cut => by rw [ownAt,P.agree _ cut,p.received]; rfl)
  have correct := prepare_bank traces cov plans hr it pa p ev (by omega)
  rw [correct,show At.received ((C.before+j+1)%2) t.2.2.val =
    At.received (C.before+j+1) t.2.2.val by simp [At.received]] at ev
  exact ⟨w,t,it,rfl,ev,P,pa,_,by rw [p.received]; rfl⟩

end

def Traffic.receipts (T : Traffic D) (traces : Updates H) (cov : TickCoverage H)
    (plans : Prepares H) (E : D.Election) {F : Flags H} (U : Fences F)
    (sent : ∀ j s r, F.sent (2*j) s r = D.Sent j s r) : Receipts D F where
  clock := traces.clock cov
  election := E
  fences := U
  dispatch := sent
  cleared := prepared traces cov plans
  writes := by
    intro r s x b w hr hs hb wr ni hit
    obtain ⟨t,i,k,⟨hk,h⟩|⟨hk,h⟩⟩ := T.writes hr hs hb wr ni hit
    · exact .inl (clear_bank traces cov plans hs hb hk hit h)
    exact .inr (copy_bank (D:=D) (traces.clock cov) hs hb hit h)
  reads := read_bank T (traces.clock cov)

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Traffic.receipts
