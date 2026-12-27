import Kernels.MoeDispatch.Exchange.Safety

/-! # All pairs touching the phase word

A read in the prepare grid is on the leader before the update, or
beyond the barrier in any lane. In stage the strong GPU accesses stand
alone. The other cases follow the launch order and grid waits. -/

namespace Lachesis.Dispatch.Exchange.Clock
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {w e : H.E} {r i j : Nat} {l : Option Nat × Loc} (K : Clock H)

def PhaseRead (r : Nat) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ q k sem v,
    H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,.read sem .ret v⟩) ∧
    t.1.val%8 = r ∧ t.1.val/8%6 ≠ 3 ∧
    (t.1.val/8%6 = 1 ∨ t.1.val/8%6 = 5 → H.PastGrid e) ∧
    (t.1.val/8%6 = 4 → sem = .strong .relaxed .gpu) ∧
    (t.1.val/8%6 = 0 → ∀ w, K.tick (2*(t.1.val/48)) r w →
      H.X.BasePath w e ∨ H.X.BasePath e w)

theorem pair (hr : r < 8) (hw : K.tick i r w) (he : K.PhaseRead r e) :
    H.X.AtomicWith w e ∨ H.X.Cause w e ∨ H.X.Cause e w := by
  obtain ⟨u,_,_,_,_,_,_,_,idx,_,wr,_⟩ := K.update hw
  obtain ⟨t,_,_,sem,_,rd,rank,active,past,strength,prepare⟩ := he
  have a : u.1.val/8/6 = u.1.val/48 := Nat.div_div_eq_div_mul _ 8 6
  have b : t.1.val/8/6 = t.1.val/48 := Nat.div_div_eq_div_mul _ 8 6
  have ur : u.1.val%8 = t.1.val%8 := by unfold updater launch at idx; omega
  rcases Nat.lt_trichotomy u.1.val t.1.val with lt|same|lt
  · have wu : H.X.thOf w = some u := by simp [thOf,wr]
    have et : H.X.thOf e = some t := by simp [thOf,rd]
    have plain : H.X.Plain e := by simp [Plain,tcgen05,issueOf,rd]
    right; left
    by_cases late : t.1.val/8%6 = 1 ∨ t.1.val/8%6 = 5
    · exact H.grid_cause wu et (past late) lt ur plain (proxy_own rd) (H.own_launch rd)
    refine H.stream_cause wu et lt ur ?_ plain (proxy_own rd)
    unfold updater launch at idx
    rcases Nat.mod_two_eq_zero_or_one i with h|h <;> omega
  · rcases Nat.mod_two_eq_zero_or_one i with h|h
    · have loc : u.1.val = launch (i/2) 0 r := by simpa [updater,h] using idx
      unfold launch at loc
      have eq : i = 2*(t.1.val/48) := by omega
      rw [eq] at hw
      have addr : H.X.address w = H.X.address e := by rw [address_own wr,address_own rd,same]; rfl
      right
      exact (prepare (by omega) w hw).imp
        (fun p => H.ok.base_cause p (proxy_own wr) (proxy_own rd) addr)
        (fun p => H.ok.base_cause p (proxy_own rd) (proxy_own wr) addr.symm)
    · have loc : t.1.val = launch (i/2) 4 r := same.symm.trans (by simpa [updater,h] using idx)
      have ht := strength (by unfold launch at loc; omega)
      subst sem
      exact .inl (K.atomic hr loc rd (by rwa [show 2*(i/2)+1 = i by omega]))
  · exact .inr (.inr (K.subsequent hr hw rd rank active (lt.trans_eq idx)))

private theorem before (hr : r < 8) (hw : K.tick i r w) (he : K.tick j r e) (lt : i < j) :
    H.X.Cause w e := by
  obtain ⟨u,_,_,_,_,_,_,_,hu,_,wr,_⟩ := K.update hw
  obtain ⟨t,_,_,_,_,_,_,_,ht,_,ev,_⟩ := K.update he
  obtain ⟨le,rank,prev⟩ := earlier hr lt hu ht
  exact H.stream_cause (u:=u) (t:=t) (by simp [thOf,wr]) (by simp [thOf,ev]) le rank prev
    (by simp [Plain,tcgen05,issueOf,ev]) (proxy_own ev)

theorem safe (hr : r < 8) (hl : l ∈ globalBytes r 0 4)
    (reads : ∀ {e}, H.X.Reads e → ¬H.X.IsInit e → H.X.In e l → K.PhaseRead r e) :
    ¬H.X.RaceAt l ∧ H.X.FedAt l := by
  constructor
  · rintro ⟨w,e,ww,mem,ni,ne,wl,el,diff,weak,ab,ba,_⟩
    obtain ⟨i,hw⟩ := K.writes hr hl ww ni wl
    rcases mem with rd|wr
    · rcases K.pair hr hw (reads rd ne el) with h|h|h
      · exact weak h
      · exact ab h
      · exact ba h
    obtain ⟨j,he⟩ := K.writes hr hl wr ne el
    rcases Nat.lt_trichotomy i j with h|rfl|h
    · exact ab (K.before hr hw he h)
    · exact ne_of_conflict ww ni diff weak (K.once hw he)
    exact ba (K.before hr he hw h)
  intro e w _ _ _ _ wr hit
  by_cases init : H.X.IsInit w
  · refine .inl (initialized (v:=2*C.before%2^32) ?_ hl init hit)
    intro b hb
    have base : (0+b)/4*4 = 0 := by omega
    have rem : (0+b)%4 = b := by omega
    rw [show S.init = C.init by rw [H.contract.program]; rfl, Calls.init,ite_eq_left hr,base,rem]
    simp [ready,Fin.ofNat,bits,pow_mul]
  obtain ⟨_,hw⟩ := K.writes hr hl wr init hit
  exact .inl ⟨_,K.advance hr hw⟩

end Lachesis.Dispatch.Exchange.Clock
#print axioms Lachesis.Dispatch.Exchange.Clock.safe
