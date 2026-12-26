import Kernels.GemmFp4.ByteOrder

/-! # A suspended handoff has the byte it needs -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {ℓ : KLaunch} {t u : Thread ℓ} {C : Stall ℓ} {c d : Slot} {i j k m n p : Nat}
  {e f q : {x // C.D x}} (a : ℓ.Admits text.program) (h : Contract ℓ text.program)

theorem num_goes {L : Nat} {b : C.E} {s : Strength Rd} {c : Cmp} {v : Val} {r : Thread ℓ × Nat} (hev : C.X.ev b = .own t r k (.acc ⟨[.hand L], .read s (.wait (.cmp c 8 false 0 false)) v⟩)) (hone : ∀ w, C.H.Writes w → C.H.In w (.hand L) → (C.H.fp w)[0]? = some (.hand L))
    (hval : ∀ w, C.H.Writes w → C.H.In w (.hand L) → (∀ w', C.H.Writes w' → C.H.In w' (.hand L) → ¬C.H.co w w') → ∃ n, C.H.wv w = .num n ∧ ∀ n', n' % 256 = n % 256 → c.on 8 false n' 0 = true) : ¬C.X.Blocked C.D C.H b := by
  classical
  intro hB
  have hbits : (C.H.space (.hand L)).bits = 8 := by rw [C.window.events.space]; rfl
  have hin : C.X.In b (.hand L) := by simp [Exec.In, Exec.fp, hev, Ev.fp]
  have hfp : C.X.fp b = [.hand L] := by simp [Exec.fp, hev, Ev.fp]
  obtain ⟨-, v', hret, hans⟩ := hB
  rw [hfp] at hret
  obtain ⟨w0, hi0, hl0⟩ := initial_word C (.hand L)
  obtain ⟨w, h1, h2, h3⟩ := last_write C.admitted (A := C.window.events.finite_noninitial.toFinset.filter fun w => C.H.Writes w ∧ C.H.In w (.hand L)) (l := Loc.hand L) (fun w hw hl => by
    by_cases hi : C.H.IsInit w
    · exact .inl hi
    · exact .inr (Finset.mem_filter.2 ⟨by simpa using hi, hw, hl⟩)) (fun a ha => (Finset.mem_filter.1 ha).2) hi0 hl0
  obtain ⟨n, hn, hc⟩ := hval w h1 h2 h3
  rcases hret with ⟨ho, w', l', ⟨h4, h5, h6, h7⟩, rfl⟩ | ⟨⟨n', rfl, -⟩, hpart⟩
  · obtain rfl : l' = .hand L := by rw [Exec.In, hfp] at h4; exact List.mem_singleton.1 h4
    obtain ⟨n', hn', -⟩ := hval w' h5 h6 h7
    rw [hn'] at ho; cases ho
  · have := (hpart w _ ⟨hin, h1, h2, h3⟩).2 0 0 (n % 256) rfl (hone w h1 h2) (by rw [hn, hbits]; simp [Val.part, bits])
    rw [hbits] at this
    simp [Val.part, bits] at this
    have he := hc n' this
    simp only [acc?, hev, Op.mapR, Option.map_some, Op.withVal, Option.some.injEq] at hans
    simp only [Op.answers, Cond.eval_cmp, he] at hans
    simp at hans


theorem Paused.withheld (w : C.Paused t c k) (spot : c.spot = grantAt)
    (slot : (tape u (wins ℓ u))[m]? = some d) (site : d.spot = grantAt) (eq : u = t)
    {e : {x // C.D x}} {x : Ev Loc} (ev : C.H.ev e = .own u (u,m) j x) (gt : k < j) : False := by
  subst u
  obtain rfl := (sorted_index (tape_sorted t _) w.here slot).2.mp (spot.trans site.symm)
  obtain ⟨b,_,_,wait,hb,_⟩ := w.wait
  exact wait.1 (C.exec.before C.hang _ _ e.2 (C.exec.upTo.order hb (C.restriction.own_iff.mp ev) (.inr ⟨rfl,gt⟩)))

include a h

theorem First.no_hand (first : C.First t c k) (spot : c.spot = grantAt)
    (zero : kind t = 0) (lead : t.2.val = 0)
    {b : C.E} {y : Val} {cmp : Cmp} (wait : C.X.WaitsAt C.D b)
    (ev : C.X.ev b = .own t (t,C.stop t) k (.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster)
      (.wait (.cmp cmp 8 false 0 false)) y⟩))
    (when_ : rank t = 0 ∧ cmp = .eq ∧ (k = 4 ∨ k = 7) ∨ rank t = 1 ∧ cmp = .ne ∧ k = 2) : False := by
  refine num_goes ev ?_ ?_ (C.blocked b wait)
  · intro w wr loc
    by_cases ini : C.H.IsInit w
    · rw [(byte_zero ini loc).1]; rfl
    obtain ⟨_,_,_,_,_,_,_,_,posted,_⟩ := byte_write a h wr loc ini
    rw [Exec.fp,posted]; rfl
  intro last wr loc final
  have odd_go : rank t = 1 → k = 2 → ¬C.H.IsInit last := by
    intro odd stage ini
    obtain ⟨u,same,side,lane,uz⟩ := leader h t 0 (by decide)
    obtain ⟨m,d,slot,op,site⟩ := at_tensor (p := grantAt) uz (.inl rfl)
    have early : time u grantAt 5 < time t c.spot k := by
      rw [spot]
      apply time_same (.inl (uz.trans zero.symm))
      simp [tick,lane,lead,stage,side,odd]
    obtain ⟨_,_,_,_,_,took,live,done⟩ := first.started a h slot op site early
    obtain ⟨n,put⟩ := ((grant_steps h uz took live).1 lane).2.1
    rw [ite_eq_right (show rank u ≠ 1 by omega),same] at put
    obtain ⟨e,he⟩ := done _ (by decide) _ put
    have ew : C.H.Writes e := by rw [Exec.Writes,acc?,he]; rfl
    have el : C.H.In e (.hand (2 * pair t)) := by simp [Exec.In,fp,he,Ev.fp]
    exact final e ew el (C.admitted.wf.co_init last e ini ew ⟨_,loc,el⟩
      (by rintro rfl; simp [Exec.IsInit,he] at ini))
  by_cases ini : C.H.IsInit last
  · refine ⟨0,(byte_zero ini loc).2,?_⟩
    rcases when_ with ⟨_,rfl,_⟩|⟨odd,_,stage⟩
    · intro n hn; simp [Cmp.on,Cmp.test] at hn ⊢; omega
    exact (odd_go odd stage ini).elim
  obtain ⟨u,m,d,n,lane,pair',slot,site,post,z,one,uniq⟩ := byte_write a h wr loc ini
  refine ⟨n,by rw [wv,acc?,post]; rfl,?_⟩
  have same : pair u = pair t := by omega
  rcases when_ with ⟨even,rfl,stage⟩|⟨odd,rfl,rfl⟩
  swap
  · have side : rank u = 0 := by
      by_contra ne
      have side : rank u = 1 := by have := rank_lt u; omega
      exact first.toPaused.withheld spot slot site (same_leader lane lead (side.trans odd.symm) same) post
        (by split <;> decide)
    intro n' hn
    have := one side
    simp [Cmp.on,Cmp.test]; omega
  by_cases odd : rank u = 1
  · intro n' hn
    rw [z odd] at hn
    simp [Cmp.on,Cmp.test]; omega
  have side : rank u = 0 := by have := rank_lt u; omega
  rw [ite_eq_right odd] at post uniq
  rcases stage with rfl|rfl
  · exact (first.toPaused.withheld spot slot site (same_leader lane lead (side.trans even.symm) same) post (by decide)).elim
  obtain ⟨s,sp,sr,sl,sz⟩ := leader h t 1 (by decide)
  obtain ⟨i,c',sl',op,at_⟩ := at_tensor (p := grantAt) sz (.inl rfl)
  have early : time s grantAt 4 < time t c.spot 7 := by
    rw [spot]
    apply time_same (.inl (sz.trans zero.symm))
    simp [tick,lead,even,sr,sl]
  obtain ⟨_,_,_,_,_,took,live,done⟩ := first.started a h sl' op at_ early
  obtain ⟨_,⟨p,put⟩,get⟩ := (grant_steps h sz took live).1 sl
  rw [ite_eq_left sr] at put
  obtain ⟨f,clear⟩ := done _ (by decide) _ put
  obtain ⟨_,read⟩ := get sr
  obtain ⟨q,got⟩ := done _ (by decide) _ read
  rw [← sp] at post uniq
  have after := clear_later a h (same.trans sp.symm) lane side slot site post clear uniq got
  exact (final f (by rw [Exec.Writes,acc?,clear]; rfl) (by simp [Exec.In,fp,clear,Ev.fp,sp]) after).elim

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.First.no_hand
