import Kernels.SpeculativeTree.ChunkTrace

/-! # Instructions of the local scan with agreed offers

An offer table gives the argument at each lane. The continuation prefers
a meeting carrying this table. Its private wait values remain arbitrary. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}

def table (pc : Nat) (f : Nat → Nat) : Offers :=
  fun l => some ⟨pc,f l.val⟩

structure OffersAt (t : S.Thread) (m pc : Nat) (f : Nat → Nat) (allow : Record → Prop) : Prop where
  matchOffer : ∀ v u, allow (Dispatch.ballot (S:=S) t m pc v u) ↔ u.ins = table pc f
  noFailure : ∀ v u, ¬allow (Dispatch.ballot (S:=S) t m pc v u).fail

def BarAt (t : S.Thread) (m pc : Nat) (allow : Record → Prop) : Prop :=
  ∀ u, allow (Dispatch.barrier (S:=S) t m pc u)

variable {v w dst flag delta bound : Nat} {a d c mask : Src Reg} {md : ShflMode}
  {f : Nat → Nat} {ok : Bool}

theorem shfl (p : T.Walk i j pc m b rs) (h : OfText (S.prog.env t) finalText.line 681 0)
    (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (none,.shfl md dst flag a d c mask))
    (hv : opd 0 b a = some v) (hd : opd 0 b d = some delta)
    (hb : opd 0 b c = some bound) (hm : opd 0 b mask = some full)
    (hv' : v < 2^32) (agree : OffersAt (S:=S) t m pc f allow)
    (source : let q := shflSrc md (t.2.2.val%32) delta bound
      f (q.1%32) = w ∧ q.2 = ok) :
    ∃ u, T.Walk i (j+1) (pc+1) (m+1) ((flag,if ok then 1 else 0)::(dst,w)::b)
      (rs ++ [(j,Dispatch.ballot (S:=S) t m pc v u)]) := by
  let e := S.prog.env t
  let s := T.state j
  let op : Instr Reg := .shfl md dst flag a d c mask
  let q := shflSrc md (t.2.2.val%32) delta bound
  let l : Fin 32 := ⟨q.1%32,Nat.mod_lt _ (by decide)⟩
  let post (u : Told) := (u.ins l).map fun z =>
    (s.set dst z.arg).set flag (if q.2 then 1 else 0)
  let chosen := { Told.all with ins := table pc f }
  have ma : op.mask.bind (s.val e) = some full := p.here.kn.opd h hm
  have mf : op.maskAt e s = full := by rw [Instr.maskAt,ma]; rfl
  have lane : e.lane.val = t.2.2.val%32 := by
    unfold e
    obtain ⟨κ,g,z⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  have step (u : Told) (k : Pick) : Instr.step e s u k op =
      meetStep e s op v false u k [] (post u) true := by
    have av : s.val e a = some v := p.here.kn.opd h hv
    have dv : s.val e d = some delta := p.here.kn.opd h hd
    have cv : s.val e c = some bound := p.here.kn.opd h hb
    simp only [op,Instr.step,av,dv,cv,Option.bind_eq_bind,Option.bind_some,lane,
      Nat.mod_eq_of_lt hv']
    rfl
  have yes : (MeetOk s chosen.ins && true) = true := by
    rw [Bool.and_true]
    apply Dispatch.all_offers
    intro z o ho
    cases ho
    change (pc == (T.state j).pc) = true
    rw [p.here.pc]; simp
  have set (u : Told) (hr : u.ins = table pc f) :
      post u = some ((s.set dst w).set flag (if ok then 1 else 0)) := by
    change f (q.1%32) = w ∧ q.2 = ok at source
    unfold post
    rw [hr,source.2,←source.1]
    rfl
  have ready : Instr.step e s chosen .all op =
      some (Dispatch.ballot (S:=S) t m pc v chosen,
        { (s.set dst w).set flag (if ok then 1 else 0) with meets := s.meets + 1 }.adv) := by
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
    have keep : T.recd j = Dispatch.ballot (S:=S) t m pc v u := by
      cases hi : post u with
      | none =>
        rw [hi] at eq
        rw [←eq] at chosenOK
        exact (agree.noFailure _ _ chosenOK.2.2).elim
      | some r => rw [hi] at eq; exact eq.symm
    rw [keep] at chosenOK
    rw [set u ((agree.matchOffer _ _).mp chosenOK.2.2)] at hz
    refine ⟨u,p.path.act (p.live h hp) keep,?_⟩
    rw [←hz]
    exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,((p.here.set _ _).set _ _).kn,trivial⟩

theorem barrier (p : T.Walk i j pc m b rs) (h : OfText (S.prog.env t) finalText.line 681 0)
    (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (none,.bar (.imm 0) (.imm 0) .sync))
    (agree : BarAt (S:=S) t m pc allow) :
    ∃ u, T.Walk i (j+1) (pc+1) (m+1) b (rs ++ [(j,Dispatch.barrier (S:=S) t m pc u)]) := by
  let env := S.prog.env t
  let op : Instr Reg := .bar (.imm 0) (.imm 0) .sync
  have hm : op.mask = some (.imm full) := rfl
  let rest (u : Told) := barEvs (env.bar 0) (0,none) 0 env.ctaSize (weight env) true (u.own 2) (u.own 3)
  have step (u c) : Instr.step env (T.state j) u c op =
      meetStep env (T.state j) op 0 false u c (rest u) (some (T.state j)) (ArgOk 0 u.ins) := rfl
  let d := Dispatch.offer (T.state j) 0
  have ready : Instr.step env (T.state j) d .all op =
      some (Dispatch.barrier (S:=S) t m pc d, {T.state j with meets := (T.state j).meets + 1}.adv) := by
    rw [step,meetStep_some (by rw [hm]; rfl) (names_full hm)
      (by unfold d; rw [Dispatch.meet_offer,Dispatch.arg_offer]; rfl),maskAt_full hm]
    unfold env
    rw [Dispatch.sync p.here.mt p.here.pc]
    rfl
  have yes : Follows (S:=S) t.1 allow (Dispatch.barrier (S:=S) t m pc d) := by
    refine ⟨?_,?_,agree d⟩
    · intro _ _ _ _ _ _ _ e; cases e
    · intro _ _ _ e; simp [Dispatch.barrier,Dispatch.rendezvous,refused] at e
  obtain ⟨u,k,hstep,good⟩ := Dispatch.picked T (p.here.fetch h hp hc) ready yes
  rw [step] at hstep
  rcases meetStep_cases hstep with ⟨_,eq,hz⟩|⟨_,eq,_⟩
  · rw [maskAt_full hm,Dispatch.sync p.here.mt p.here.pc] at eq
    refine ⟨u,p.path.act (p.live h hp) eq,?_⟩
    rw [hz]
    exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,p.here.kn,trivial⟩
  · exact (good.2.1 _ _ _ eq).elim

end Lachesis.SpeculativeTree.Fine
