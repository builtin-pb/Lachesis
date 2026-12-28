import Kernels.SpeculativeTree.FineMeet

/-! # Reduction of the fallback candidates by signed warp maximum -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {v w dst a mask : Nat} {f : Nat → Nat}

theorem redux (p : T.Walk i j pc m b rs) (h : OfText (S.prog.env t) finalText.line 681 0)
    (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (none,.redux (.max 32 true) (2^31) dst (.reg a) (.reg mask)))
    (hv : b.lookup a = some v) (hm : b.lookup mask = some full)
    (hv' : v < 2^32) (agree : OffersAt (S:=S) t m pc f allow)
    (hresult : reduxOf (.max 32 true) (2^31) (table pc f) = w) :
    ∃ u, T.Walk i (j+1) (pc+1) (m+1) ((dst,w)::b)
      (rs ++ [(j,Dispatch.ballot (S:=S) t m pc v u)]) := by
  let e := S.prog.env t
  let s := T.state j
  let op : Instr Reg := .redux (.max 32 true) (2^31) dst (.reg a) (.reg mask)
  let post (u : Told) := some (s.set dst (reduxOf (.max 32 true) (2^31) u.ins))
  let chosen := { Told.all with ins := table pc f }
  have ma : op.mask.bind (s.val e) = some full := p.here.kn hm
  have mf : op.maskAt e s = full := by rw [Instr.maskAt,ma]; rfl
  have step (u : Told) (k : Pick) : Instr.step e s u k op =
      meetStep e s op v false u k [] (post u) true := by
    have av : s.val e (.reg a) = some v := p.here.kn hv
    unfold op
    rw [Instr.step,av]
    simp only [Option.bind_eq_bind,Option.bind_some,Nat.mod_eq_of_lt hv']
    rfl
  have yes : (MeetOk s chosen.ins && true) = true := by
    rw [Bool.and_true]
    apply Dispatch.all_offers
    intro z o ho
    cases ho
    change (pc == (T.state j).pc) = true
    rw [p.here.pc]; simp
  have set (u : Told) (hr : u.ins = table pc f) : post u = some (s.set dst w) := by
    unfold post
    rw [hr,hresult]
  have ready : Instr.step e s chosen .all op =
      some (Dispatch.ballot (S:=S) t m pc v chosen,
        { s.set dst w with meets := s.meets + 1 }.adv) := by
    rw [step,set chosen rfl,meetStep_some (by rw [ma]; rfl)
      (by rw [mf]; exact full_names _) yes,mf]
    unfold e s
    rw [Dispatch.sync p.here.mt p.here.pc]
    rfl
  have good : Follows (S:=S) t.1 allow (Dispatch.ballot (S:=S) t m pc v chosen) := by
    refine ⟨?_,?_,(agree.matchOffer _ _).mpr rfl⟩
    · intro _ _ _ _ _ _ _ e; cases e
    · intro _ _ _ e; simp [Dispatch.ballot,Dispatch.rendezvous,refused] at e
  have fetch := p.here.fetch h hp hc
  obtain ⟨u,k,hstep⟩ := T.took fetch ⟨_,_,_,_,ready⟩
  have chosenOK := T.prefer j ⟨_,_,valid_of fetch ready,good⟩
  change Instr.step e s u k op = _ at hstep
  rw [step] at hstep
  obtain ⟨_,eq,hz⟩ := meetStep_read hstep
  cases he : MeetOk s u.ins && true with
  | false =>
    simp only [he,Bool.false_eq_true,↓reduceIte,Option.isSome_none] at eq
    exact (chosenOK.2.1 _ _ _ eq.symm).elim
  | true =>
    simp only [he,↓reduceIte,mf] at eq hz
    have sync : syncEvs e s full v false u ++ [] = (Dispatch.ballot (S:=S) t m pc v u).own := by
      unfold e s
      rw [Dispatch.sync p.here.mt p.here.pc]
      rfl
    rw [sync] at eq
    have keep : T.recd j = Dispatch.ballot (S:=S) t m pc v u := eq.symm
    rw [keep] at chosenOK
    rw [set u ((agree.matchOffer _ _).mp chosenOK.2.2)] at hz
    refine ⟨u,p.path.act (p.live h hp) keep,?_⟩
    rw [←hz]
    exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,(p.here.set _ _).kn,trivial⟩

end Lachesis.SpeculativeTree.Fine
