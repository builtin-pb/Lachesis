import Proofs.Snapshot.Fp4Gemm.StallTake

/-! # What a thread stopped at the allocation lacks

By the stage it waits at: its warp, the other CTA's hand on the byte, or lane 0's second arrival; each is due earlier
(`take_behind`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t s : Thread ℓ} {a i j k st m n : Nat} {r : StepOut Loc} {c : Slot} {p : Spot} {e : {e // C.D e}}

theorem tick_even (lane : t.2.val = 0) (even : rank t = 0) (k : Nat) : tick t 643 k = if k < 8 then k else k+12 := by
  unfold tick; simp only [ite_true,lane,even,Nat.zero_mod]; split_ifs <;> omega
theorem tick_odd (lane : t.2.val = 0) (odd : rank t = 1) (k : Nat) : tick t 643 k = if k < 2 then k else k+10 := by
  unfold tick; simp only [ite_true,lane,odd,Nat.zero_mod,one_ne_zero,ite_false]
theorem tick_mate (lane : t.2.val % 32 ≠ 0) (k : Nat) : tick t 643 k = if k < 2 then k else k+40 := by
  unfold tick; simp only [ite_true,lane,ite_false]

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins)
include H T

theorem lacks_at (zero : kind t = 0) (zero' : kind s = 0) (made : ∃ b ∈ tapes wins s, b.spot = grantAt ∧ C.Behind (tapes wins) s b.spot k)
    (lt : tick s 643 k < tick t 643 a) : Lacks C wins t grantAt a := by
  obtain ⟨b,mem,spot,behind⟩ := made
  refine ⟨s,b,mem,k,behind,?_⟩
  rw [spot]; exact time_same (.inl (zero'.trans zero.symm)) _ lt

/-- The even lane sets the byte before the odd one can go on. -/
theorem lacks_set (l1 : t.2.val = 0) (odd : rank t = 1) (zero : kind t = 0) (R : Row T t grantAt (live t) r) {b : C.E}
    (pause : C.X.WaitsAt C.D b) (pos : C.name b = .own t (live t) 2 0) {x : Val}
    (at_ : ownAt C.runs t (live t) 2 0 = some (.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) x⟩)) :
    Lacks C wins t grantAt 2 := by
  obtain ⟨s,ps,rs,ls,zs⟩ := H.host.lane0 t 0 (by decide)
  refine H.lacks_at T zero zs (H.late_at T (k := 6) (grant_made zs) (fun _ => rfl) (fun m r R₀ good => ?_) (fun m r R₀ => ?_))
    (by rw [tick_even ls rs,tick_odd l1 odd]; decide)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := H.host.grant0 good (by omega) rs R₀.run
    exact ⟨_,rfl⟩
  rintro ⟨e,name⟩
  /- The byte is set, so this wait answers. -/
  have evb := Prog.ev_own C.index.atName pos at_
  have good := H.fine_at T (fun _ => rfl) R₀ name
  obtain ⟨mt,b₀,_,_,_,_,_,_,_,_,_,_,shape⟩ := H.host.grant0 good (by omega) rs R₀.run
  have ev := v.index.own name R₀.row (v := .acc ⟨[.hand (2 * pair s)],.write (.strong .relaxed .cluster) (b₀+1)⟩) (by rw [shape]; rfl)
  rw [ps] at ev
  have one := H.set_value T ls rs R₀ good ev name (x := b₀+1) (by simp [Exec.wv,Exec.acc?,ev,Op.mapR])
  rw [one] at ev
  refine absurd (hand_answer (v := v) pause evb ev (by decide) fun e' we no inE' => ?_) (by decide)
  cases H.change T (.inr ⟨_,rfl⟩) we no inE' with
  | gives l0 p0 q0 R' name' _ =>
    obtain rfl := pair_eq (by omega) (q0.trans rs.symm) l0 ls
    obtain ⟨rfl,_⟩ := R'.same R₀
    exact .inl (v.index.inj (name'.trans name.symm))
  | takes l0 p0 q0 R' name' ev' =>
    obtain rfl := pair_eq (by omega) (q0.trans odd.symm) l0 l1
    obtain ⟨rfl,_⟩ := R'.same R
    exact (withheld H pause pos at_ ev' (.inr ⟨rfl,by decide⟩)).elim

/-- The odd lane empties the byte before the even one's last look answers. -/
theorem lacks_empty (l0 : t.2.val = 0) (even : rank t = 0) (zero : kind t = 0) (R : Row T t grantAt (live t) r) {b : C.E}
    (pause : C.X.WaitsAt C.D b) (pos : C.name b = .own t (live t) 8 0) {x : Val}
    (at_ : ownAt C.runs t (live t) 8 0 = some (.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) x⟩)) :
    Lacks C wins t grantAt 8 := by
  obtain ⟨s,ps,rs,ls,zs⟩ := H.host.lane0 t 1 (by decide)
  refine H.lacks_at T zero zs (H.late_at T (k := 4) (grant_made zs) (fun _ => rfl) (fun m r R₀ good => ?_) (fun m r R₀ => ?_))
    (by rw [tick_even l0 even,tick_odd ls rs]; decide)
  · obtain ⟨_,_,_,_,rfl⟩ := H.host.grant1 good (by omega) rs R₀.run
    exact ⟨_,rfl⟩
  rintro ⟨e,name⟩
  have evb := Prog.ev_own C.index.atName pos at_
  have good := H.fine_at T (fun _ => rfl) R₀ name
  obtain ⟨mt,b₀,_,_,shape⟩ := H.host.grant1 good (by omega) rs R₀.run
  have ev := v.index.own name R₀.row (v := .acc ⟨[.hand (2 * pair s)],.write (.strong .relaxed .cluster) 0⟩) (by rw [shape]; rfl)
  refine absurd (hand_answer (v := v) pause evb (ps ▸ ev) (by decide) fun e' we no inE' => ?_) (by decide)
  cases H.change T (.inr ⟨_,rfl⟩) we no inE' with
  | gives l0' p0 q0 R' name' _ =>
    obtain rfl := pair_eq (by omega) (q0.trans even.symm) l0' l0
    exact .inr (H.emptied_later T l0' q0 R' name' ls rs ps R₀ good ev)
  | takes l0' p0 q0 R' name' ev' =>
    obtain rfl := pair_eq (by omega) (q0.trans rs.symm) l0' ls
    obtain ⟨rfl,_⟩ := R'.same R₀
    exact .inl (v.index.inj (name'.trans name.symm))

/-- **A thread stopped at the allocation, and not at its warp's meeting, lacks a thread stopped at an earlier time.** -/
theorem take_behind (wait : C.At t (live t) a) (hc : (tape t (wins t))[live t]? = some c) (spot : c.spot = grantAt) :
    C.Joining t (live t) ∨ Lacks C wins t c.spot a := by
  obtain ⟨c',r,hc',op,row,blocks,_,run⟩ := H.here T wait.waiting
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have zero := ((steps_iff (t := t) (win := wins t) (p := c.spot) (by rw [spot]; decide)).mp ⟨c,List.mem_of_getElem? hc,op,rfl⟩).1
  have R : Row T t grantAt (live t) r := ⟨le_rfl,row,⟨c,hc,op,spot⟩,spot ▸ run⟩
  have good := (heads rfl R.run (H.clean le_rfl) blocks).1
  have meets : c.meets := by rw [← call_mask T (List.mem_of_getElem? hc) op ((v.run t).st (live t)),spot]; rfl
  rw [spot]
  /- Who has made the second arrival; for a lane other than 0, who has not. -/
  have last {b : C.E} {st : Nat} {w : Val} (pause : C.X.WaitsAt C.D b) (pos : C.name b = .own t (live t) st 0)
      (at_ : ownAt C.runs t (live t) st 0 = some (.acc ⟨[((ℓ.prog program).env t).meet ((v.run t).st (live t)).meets],.read .weak (.wait (.reached 33)) w⟩)) :
      Lacks C wins t grantAt a ∨ ¬Extra C.X C.D (.meet t.1 (t.2.val/32) (C.clock t (live t))) := by
    have := H.counted T hc meets pause (Prog.ev_own C.index.atName pos at_) a
    rwa [spot] at this
  have mine {b : C.E} {st : Nat} {w w' : Val} (l0 : 2 ≤ st) (pause : C.X.WaitsAt C.D b) (pos : C.name b = .own t (live t) (st+1) 0)
      (at_ : (r.own[st+1]?).bind (·[0]?) = some (.acc ⟨[((ℓ.prog program).env t).meet ((v.run t).st (live t)).meets],.read .weak (.wait (.reached 33)) w⟩))
      (arr : (r.own[st]?).bind (·[0]?) = some (.acc ⟨[((ℓ.prog program).env t).meet ((v.run t).st (live t)).meets],.rmw .weak .rendezvousArrive none w'⟩)) :
      Lacks C wins t grantAt a := by
    refine (last pause pos (by rw [ownAt,row]; exact at_)).resolve_right fun no => no ?_
    obtain ⟨e,name,_⟩ := C.prior pause pos (.inr ⟨rfl,Nat.lt_succ_self st⟩) (show ownAt C.runs t (live t) st 0 = some _ by rw [ownAt,row]; exact arr)
    exact H.extra_of T hc meets (spot ▸ R) rfl rfl l0 arr (by rw [H.named]; exact name)
  by_cases lane : t.2.val % 32 = 0
  swap
  · obtain ⟨mt,w,shape⟩ := H.host.grant2 good lane R.run
    rcases H.held_at wait row (congrArg StepOut.own shape) with join | ⟨b,k,j,x,pause,pos,rfl,part,test⟩
    · exact .inl join
    right
    rcases k with _|k <;> rcases j with _|j <;> simp [both'] at part
    subst part
    rcases last pause pos (by rw [ownAt,row,shape]; rfl) with done | no
    · exact done
    /- Lane 0 has not arrived again. -/
    obtain ⟨s,cs,ls⟩ : ∃ s : Thread ℓ, s.1.val = t.1.val ∧ s.2.val = 0 := ⟨(t.1,⟨0,by have := H.host.threads; omega⟩),rfl,rfl⟩
    have warp : t.2.val/32 = 0 := by unfold kind at zero; split_ifs at zero <;> omega
    have zs : kind s = 0 := by simp [kind,ls]
    have not {q m : Nat} {r} (two : 1 < q) (R₀ : Row T s grantAt m r) {w}
        (arr : (r.own[q]?).bind (·[0]?) = some (.acc ⟨[((ℓ.prog program).env s).meet ((v.run s).st m).meets],.rmw .weak .rendezvousArrive none w⟩))
        {e} (name : v.name e = .own s m q 0) : False := no (H.extra_of T hc meets (s := s) (spot ▸ R₀) cs (by rw [warp,ls]) two arr name)
    have two := rank_lt s
    rcases (show rank s = 0 ∨ rank s = 1 by omega) with even | odd
    · /- Its second arrival is stage 8 or 9, as it looks at the byte again or not; so it has not done stage 9. -/
      refine H.lacks_at T (a := 2) zero zs (H.late_at T (k := 9) (grant_made zs) (fun _ => rfl) (fun m' r' R' ok => ?_) (fun m' r' R' => ?_))
        (by rw [tick_even ls even,tick_mate lane]; decide)
      · obtain ⟨_,_,_,_,_,_,_,_,_,tail,_,_,rfl⟩ := H.host.grant0 ok (by rw [ls]) even R'.run
        rcases tail with rfl | rfl <;> exact ⟨_,rfl⟩
      rintro ⟨e,name⟩
      obtain ⟨_,_,_,_,_,w,w',_,_,tail,_,_,shape⟩ := H.host.grant0 (H.fine_at T (fun _ => rfl) R' name) (by rw [ls]) even R'.run
      rcases tail with rfl | rfl
      · have ev := v.index.own name R'.row (v := .acc ⟨[((ℓ.prog program).env s).meet ((v.run s).st m').meets],.read .weak (.wait (.reached 33)) w'⟩) (by rw [shape]; rfl)
        obtain ⟨q,hq⟩ := v.index.part.earlier ev (by rw [Exec.obj,Exec.acc?,ev]; rfl) (by rw [Exec.Reads,Exec.acc?,ev]; rfl) (i' := m') (k' := 8) (j' := 0)
          (y := .acc ⟨[((ℓ.prog program).env s).meet ((v.run s).st m').meets],.rmw .weak .rendezvousArrive none w⟩) (.inr ⟨rfl,by decide⟩) (by rw [ownAt,R'.row,Option.bind_some,shape]; rfl)
        exact not (q := 8) (by decide) R' (by rw [shape]; rfl) (v.index.stage hq R'.row (by rw [shape]; rfl))
      · exact not (by decide) R' (by rw [shape]; rfl) name
    · refine H.lacks_at T (a := 2) zero zs (H.late_at T (k := 5) (grant_made zs) (fun _ => rfl) (fun m' r' R' ok => ?_) (fun m' r' R' => ?_))
        (by rw [tick_odd ls odd,tick_mate lane]; decide)
      · obtain ⟨_,_,_,_,rfl⟩ := H.host.grant1 ok (by rw [ls]) odd R'.run; exact ⟨_,rfl⟩
      · rintro ⟨e,name⟩
        obtain ⟨_,_,_,_,shape⟩ := H.host.grant1 (H.fine_at T (fun _ => rfl) R' name) (by rw [ls]) odd R'.run
        exact not (by decide) R' (by rw [shape]; rfl) name
  have l0 := first_lane zero lane
  have two := rank_lt t
  rcases (show rank t = 0 ∨ rank t = 1 by omega) with even | odd
  · obtain ⟨mt,b₀,y,y',u,w,w',cells,more,tail,_,_,shape⟩ := H.host.grant0 good lane even R.run
    rcases H.held_at wait row (congrArg StepOut.own shape) with join | ⟨b,k,j,x,pause,pos,rfl,part,test⟩
    · exact .inl join
    right
    rcases tail with rfl | rfl <;> rcases k with _|_|_|_|_|_|_|_|_|k <;> rcases j with _|j <;>
      simp [ask,glance,Fp4.pass,save,again,both'] at part <;> subst part <;> first
      | (cases test; done)
      | exact (H.has_room T l0 even R good pause (.inl rfl) pos).elim
      | exact (H.has_room T l0 even R good pause (.inr rfl) pos).elim
      | exact (H.byte_empty T l0 even R pause pos (by rw [ownAt,row,shape]; rfl)).elim
      | exact H.lacks_empty T l0 even zero R pause pos (by rw [ownAt,row,shape]; rfl)
      | exact mine (st := 8) (by decide) pause pos (by rw [shape]; rfl) (by rw [shape]; rfl)
      | exact mine (st := 9) (by decide) pause pos (by rw [shape]; rfl) (by rw [shape]; rfl)
  · obtain ⟨mt,b₀,w,w',shape⟩ := H.host.grant1 good lane odd R.run
    rcases H.held_at wait row (congrArg StepOut.own shape) with join | ⟨b,k,j,x,pause,pos,rfl,part,test⟩
    · exact .inl join
    right
    rcases k with _|_|_|_|_|k <;> rcases j with _|j <;>
      simp [glance,Fp4.pass,save,again,both'] at part <;> subst part <;> first
      | (cases test; done)
      | exact H.lacks_set T l0 odd zero R pause pos (by rw [ownAt,row,shape]; rfl)
      | exact mine (st := 5) (by decide) pause pos (by rw [shape]; rfl) (by rw [shape]; rfl)

end Halt
end Lachesis.Fp4
