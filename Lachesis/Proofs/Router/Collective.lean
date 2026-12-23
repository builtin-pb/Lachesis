import Proofs.Router.Control

/-!
# Advancing a warp meeting

A rendezvous sends the same offer on success and on failure. We first
prove the local obligation on that offer. It is then legal to use the
other lanes' obligations from the induction, including the presence of
every supplier at a returned wait.
-/

namespace Lachesis.Router
open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {u : Nat → Offers} {rs : List (StepOut Loc)}
  {pc m k δ j : Nat} {s : State} {r : StepOut Loc}

theorem Trace.ready (h : Trace t u rs j 6) (hl : leader u < 32) :
    Published t u rs j := by
  refine ⟨?_,hl⟩
  intro k p hp
  have lt : k < 6 := by cases hp <;> decide
  have hn : Needed t u k := by cases hp <;> simp_all [Needed]
  obtain ⟨fp,v,hs,hv⟩ := h.stored lt hn
  cases hs with
  | output ho =>
    unfold Needed at hn; cases ho <;> omega
  | shared h' =>
    have : ∀ a b, Publishes t u a b → a = k → b = p := by
      intro a b hb he
      cases hp <;> cases hb <;> first | rfl | contradiction
    rw [← this _ _ h' rfl]
    exact ⟨v,hv⟩
  | «local» => omega

theorem Challenge.peers (y : Challenge ℓ d) : y.env.peers = 32 :=
  Warp.peers (d := d) (by rw [y.hc.nthreads]) y.t

theorem Challenge.lanes (y : Challenge ℓ d) : y.env.lanes = full := by
  change (ℓ.env d y.t.1 y.t.2).lanes = full
  rw [KLaunch.env_lanes,List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := y.threads
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]
    have := y.hc.nthreads
    omega

/-- The kernel meets with a full mask, with only the CTA barrier
appending further stages to the warp wait. -/
theorem At.sync (h : At y pc m k δ s)
    (hn : m < rounds y.t.2.val) (he : y.tape.st j = s) (hj : j ≤ pc + δ)
    (ha : y.active j m) (ht : Trace y.t y.u y.rs j k)
    (hw : 7 ≤ m → Passed y.t y.rs j) (hi : y.rs[j]? = some r)
    {x : Nat} {mt : Meet} {ins : Instr Reg} {rest : List (List (Ev Loc))} {ok : Bool}
    {os : Option State}
    (hs : meetStep y.env s ins x false mt rest os ok = some (r,y.tape.st (j+1)))
    (hextra : (m ≠ 6 ∧ rest = [] ∧ ok) ∨
      (m = 6 ∧ Published y.t y.u y.rs j ∧ ok = ArgOk 0 mt.1 ∧
        ∃ v w, rest = barEvs (.bar y.t.1 0) (0, none) 0 256 1 true v w))
    (hsend : y.u m y.env.lane = some ⟨pc,x⟩ →
      Sent y.u (y.t.2.val/32) m y.env.lane ⟨pc,x⟩) :
    mt.1 = y.u m ∧ Gathered y.u (y.t.2.val/32) m ∧
      y.u m y.env.lane = some ⟨pc,x⟩ ∧
      ∀ z, os = some z → z.pc = pc → z.meets = m → z.fault = false →
        (m+1 ≤ 5 → z.elected = none) →
        At y (pc+1) (m+1) k δ {z with meets := m+1}.adv := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hs
  obtain ⟨_,_,_,_,_,_,hs⟩ := hs
  have offer : Warp.MeetR r (.meet y.t.1 (y.t.2.val/32) m) ⟨pc,x⟩ mt.1 := by
    refine ⟨0,0,?_⟩
    split at hs <;> have h' := congrArg Prod.fst hs <;>
      dsimp only at h' <;> subst r <;>
      simp [syncEvs,meetEv,h.count,h.place,Challenge.env,Warp.env_meet]
  obtain ⟨hu,hq⟩ := y.instanceAt hi offer
  have hg := hsend hq
  have pass : MeetOk s mt.1 && ok := by
    by_contra bad
    simp only [bad,↓reduceIte,Prod.mk.injEq] at hs
    obtain ⟨rfl,hf⟩ := hs
    obtain ⟨hm,hb⟩ := y.failed ha hi (by rw [he]) (he ▸ h.count)
      (by rw [← hf]) (by rw [← hf,he]) (by rw [he,h.place]; exact hg)
    rw [he] at hm
    rcases hextra with ⟨_,_,ho⟩|⟨hm6,_,ho,_⟩
    · simp [hm,ho] at bad
    · simp [hm,ho,hb hm6] at bad
  simp only [pass,↓reduceIte,Prod.mk.injEq] at hs
  obtain ⟨rfl,hz⟩ := hs
  obtain ⟨hall,hnx⟩ := y.returned (x := x) (mt := mt) ha hi
    (by rw [he,h.count]) hn (by
      rw [he]
      rcases hextra with ⟨hne,hr,_⟩|⟨hm,_,_,v,w,hr⟩
      · exact .inl ⟨hne,by simp only [hr,List.append_nil]⟩
      · exact .inr ⟨hm,v,w,by rw [hr]⟩) (by rw [he,h.place]; exact hg)
  refine ⟨hu,hall,hq,?_⟩
  intro z hos hp hm hf hv
  have hh : Other y.t y.u y.rs j ⟨syncEvs y.env s x false mt ++ rest,[]⟩ ∧
      (7 ≤ m+1 → Passed y.t y.rs (j+1)) := by
    rcases hextra with ⟨hne,rfl,_⟩|⟨hm6,hr,_,v,w,rfl⟩
    · refine ⟨?_,fun hb => (hw (by omega)).later⟩
      simp only [List.append_nil,syncEvs,meetEv,y.peers,h.count,Challenge.env,Warp.env_meet]
      exact .warp
    · refine ⟨?_,fun _ => ⟨j,by omega,_,hi,v.phase,w,by rfl⟩⟩
      have hp' := y.peers
      simp only [syncEvs,meetEv,h.count,hm6,hp',barEvs,↓reduceIte,Challenge.env,Warp.env_meet]
      exact .bar hr
  refine ⟨congrArg Nat.succ hp,rfl,hf,hv,j+1,?_,(List.getElem?_eq_some_iff.mp hi).1,by omega,
    hnx,ht.next hi hh.1,hh.2⟩
  rw [← hz,hos,Option.map_some,Option.getD_some,hm]


namespace Point

variable {b : Regs} {x dest : Nat} {a : Src Reg}

/-- An unsigned warp maximum. Only low-word reductions have a
selection obligation. The other maxima can be arbitrary words. -/
theorem redux (h : Point y pc m k δ b)
    (hc : instruction pc = (none,.redux (.max 32 false) 0 dest a (.imm full)))
    (hx : operand y b a = some x)
    (hp : pc < 692) (hb : pc+δ ≤ 800)
    (hn : m < rounds y.t.2.val) (h6 : m ≠ 6)
    (send : y.u m y.env.lane = some ⟨pc,x % 2^32⟩ →
      Sent y.u (y.t.2.val/32) m y.env.lane ⟨pc,x % 2^32⟩) :
    y.u m y.env.lane = some ⟨pc,x % 2^32⟩ ∧ Gathered y.u (y.t.2.val/32) m ∧
    Point y (pc+1) (m+1) k δ ((dest,reduxOf (.max 32 false) 0 (y.u m))::b) := by
  obtain ⟨s,hs,hr⟩ := h
  have hl := y.fetch hp hc
  rw [← hs.place] at hl
  have he := hr.operand y hx
  let op := Instr.redux (.max 32 false) 0 dest a (.imm full)
  have can : Can y.env s op := by
    let mt : Meet := (fun _ => none,.num 0,.num 0)
    have h : (Instr.step y.env s op mt).isSome := by
      simp only [op,Instr.step,he,Option.bind_eq_bind,Option.bind_some]
      simp [meetStep,Instr.mask,TState.val,guard,full]
    obtain ⟨⟨r,z⟩,hz⟩ := Option.isSome_iff_exists.mp h
    exact ⟨mt,r,z,hz⟩
  obtain ⟨j,r,heq,hj,ha,ht,hw,hi,hv⟩ := hs.step hb (can.valid hl rfl hs.clear)
  obtain ⟨mt,hstep⟩ := took hl rfl hs.clear hv
  change Meet at mt
  simp only [Instr.step,he,Option.bind_eq_bind,Option.bind_some] at hstep
  obtain ⟨hu,hg,ho,hnext⟩ := hs.sync hn heq hj ha ht hw hi hstep (.inl ⟨h6,rfl,rfl⟩) send
  have hz := hnext _ rfl hs.place hs.count hs.clear (fun h => hs.vote (by omega))
  refine ⟨ho,hg,_,hz,?_⟩
  rw [← hu]
  exact hr.add _ _

theorem elect (h : Point y 157 5 k δ b) (hx : b.lookup 127 = some full)
    (hb : 157+δ ≤ 800) :
    leader y.u < 32 ∧ Point y 158 6 k δ
      ((131,if leader y.u = y.t.2.val%32 then 1 else 0)::(130,leader y.u)::b) := by
  obtain ⟨s,hs,hr⟩ := h
  have hl : y.env.code[157]? = some (none,.elect 130 131 (.reg 127)) := y.fetch (by decide) rfl
  rw [← hs.place] at hl
  have he := hr hx
  have can : Can y.env s (.elect 130 131 (.reg 127)) := by
    let mt : Meet := (fun _ => none,.num 0,.num 0)
    have h : (Instr.step y.env s (.elect 130 131 (.reg 127)) (mt,0)).isSome := by
      simp [Instr.step,y.lanes,hs.vote (by decide),he,meetStep,Instr.mask,TState.val,guard,full]
    obtain ⟨⟨r,z⟩,hz⟩ := Option.isSome_iff_exists.mp h
    exact ⟨(mt,0),r,z,hz⟩
  obtain ⟨j,r,heq,hj,ha,ht,hw,hi,hv⟩ := hs.step hb (can.valid hl rfl hs.clear)
  obtain ⟨c,hstep⟩ := took hl rfl hs.clear hv
  change Meet × Nat at c
  obtain ⟨mt,x⟩ := c
  simp only [Instr.step,hs.vote (by decide),true_or,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.guard_eq_some'] at hstep
  obtain ⟨_,hbit,_,_,hstep⟩ := hstep
  simp only [y.lanes, full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hbit
  have hn : 5 < rounds y.t.2.val := by unfold rounds; split <;> decide
  obtain ⟨hu,hg,_,hnext⟩ := hs.sync hn heq hj ha ht hw hi hstep (.inl ⟨by decide,rfl,rfl⟩)
    (fun _ => by constructor <;> simp [meetingPc,groupLow,expertLow] <;> omega)
  obtain ⟨eq,hb⟩ := hg.elected x
  rw [hu,eq] at hnext
  exact ⟨hb,_,hnext _ rfl hs.place hs.count hs.clear (by omega),(hr.add _ _).add _ _⟩


theorem shuffle (h : Point y pc m k δ b)
    {md : ShflMode} {p v : Nat}
    (hc : instruction pc = (none,.shfl md dest p a (.imm v) (.imm 31) (.imm full)))
    (hx : operand y b a = some x)
    (hp : pc < 692) (hb : pc+δ ≤ 800)
    (hn : m < rounds y.t.2.val) (h6 : m ≠ 6)
    (send : Sent y.u (y.t.2.val/32) m y.env.lane ⟨pc,x % 2^32⟩) :
    let pair := shflSrc md y.env.lane v 31
    y.u m y.env.lane = some ⟨pc,x % 2^32⟩ ∧ Gathered y.u (y.t.2.val/32) m ∧
      ∃ o, y.u m ⟨pair.1%32,Nat.mod_lt _ (by decide)⟩ = some o ∧
        Point y (pc+1) (m+1) k δ ((p,if pair.2 then 1 else 0)::(dest,o.arg)::b) := by
  obtain ⟨s,hs,hr⟩ := h
  have hl := y.fetch hp hc
  rw [← hs.place] at hl
  have he := hr.operand y hx
  let op := Instr.shfl md dest p a (.imm v) (.imm 31) (.imm full)
  have can : Can y.env s op := by
    let mt : Meet := (fun _ => none,.num 0,.num 0)
    have h : (Instr.step y.env s op mt).isSome := by
      simp only [op,Instr.step,he,Option.bind_eq_bind,Option.bind_some]
      simp [meetStep,Instr.mask,TState.val,guard,full]
    obtain ⟨⟨r,z⟩,hz⟩ := Option.isSome_iff_exists.mp h
    exact ⟨mt,r,z,hz⟩
  obtain ⟨j,r,heq,hj,ha,ht,hw,hi,hv⟩ := hs.step hb (can.valid hl rfl hs.clear)
  obtain ⟨mt,hstep⟩ := took hl rfl hs.clear hv
  change Meet at mt
  have imm (n : Nat) : s.val y.env (.imm n) = some n := rfl
  simp only [Instr.step,he,imm,Option.bind_eq_bind,Option.bind_some] at hstep
  obtain ⟨hu,hg,ho,hnext⟩ := hs.sync hn heq hj ha ht hw hi hstep (.inl ⟨h6,rfl,rfl⟩) (fun _ => send)
  let pair := shflSrc md y.env.lane v 31
  obtain ⟨o,he,_⟩ := hg ⟨pair.1%32,Nat.mod_lt _ (by decide)⟩
  rw [hu,he,Option.map_some] at hnext
  exact ⟨ho,hg,o,he,_,hnext _ rfl hs.place hs.count hs.clear (fun h => hs.vote (by omega)),
    (hr.add _ _).add _ _⟩

theorem bar (h : Point y 173 6 6 12 b) (hl : leader y.u < 32) : Point y 174 7 6 12 b := by
  obtain ⟨s,hs,hr⟩ := h
  have hc : y.env.code[173]? = some (none,.bar (.imm 0) (.imm 0) .sync) := y.fetch (by decide) rfl
  rw [← hs.place] at hc
  have hw : weight y.env = 1 := by simp [weight,y.peers]
  have hcta : y.env.ctaSize = 256 := by
    change 32 * ((ℓ.nthreads + 31)/32) = 256
    rw [y.hc.nthreads]
  have can : Can y.env s (.bar (.imm 0) (.imm 0) .sync) := by
    let mt : Meet := (fun _ => none,.num 0,.num 0)
    have h : (Instr.step y.env s (.bar (.imm 0) (.imm 0) .sync) (mt,.num 0,.num 0)).isSome := by
      simp [Instr.step,TState.barId,Env.barCount,meetStep,Instr.mask,TState.val,guard,full]
    obtain ⟨⟨r,z⟩,hz⟩ := Option.isSome_iff_exists.mp h
    exact ⟨(mt,.num 0,.num 0),r,z,hz⟩
  obtain ⟨j,r,heq,hj,ha,ht,hpass,hi,hv⟩ := hs.step (by decide) (can.valid hc rfl hs.clear)
  obtain ⟨c,hstep⟩ := took hc rfl hs.clear hv
  change Meet × Val × Val at c
  obtain ⟨mt,v,w⟩ := c
  change meetStep y.env s (.bar (.imm 0) (.imm 0) .sync) 0 false mt
    (barEvs (.bar y.t.1 0) (0, none) 0 y.env.ctaSize (weight y.env) true v w) (some s) (ArgOk 0 mt.1) =
      some (r,y.tape.st (j+1)) at hstep
  rw [hw,hcta] at hstep
  have hn : 6 < rounds y.t.2.val := by unfold rounds; split <;> decide
  obtain ⟨_,_,_,hnext⟩ := hs.sync hn heq hj ha ht hpass hi hstep
    (.inr ⟨rfl,ht.ready hl,rfl,v,w,rfl⟩)
    (fun _ => by constructor <;> simp [meetingPc,groupLow,expertLow])
  exact ⟨_,hnext _ rfl hs.place hs.count hs.clear (by omega),hr⟩

end Point
end Lachesis.Router
