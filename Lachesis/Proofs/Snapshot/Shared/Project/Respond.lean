import Proofs.Snapshot.Shared.Project.Operation

/-! # The instruction proofs for residual requests -/

namespace Lachesis.Project.Request

open Flow

variable {L : Type} {e : Env Nat L} {s z : State} {ρ : Valuation}
  {inp : Inputs} {b : Bank} {a m : Src Nat} {v : Term}

private theorem value (hw : inp.window = e.window) (hs : Sound ρ inp.reduce) (hb : Holds ρ b s)
    (hv : exactArg inp b a = some v) : s.val e a = some (v.eval ρ) := by
  unfold exactArg at hv
  cases ht : read inp.reduce inp.window b a with
  | none => simp [ht] at hv
  | some t =>
    cases t with
    | none => simp [ht] at hv
    | some t =>
      simp [ht] at hv
      subst t
      rw [hw] at ht
      obtain ⟨n,hn,he⟩ := hb.read (e := e) hs ht
      rw [fits_term.mp he]
      exact hn

/-- A primitive is executable, and every result has its stated form.
The result bank is required only when the reply matches. -/
def Responds (e : Env Nat L) (ρ : Valuation) (s : State)
    (i : Instr Nat) (o : Request Nat) (u : Bank) : Prop :=
  Can e s i ∧ ∀ r z, Took e s i r z → o.Record e r z ∧
    (o.Return z → z.pc = s.pc+1 ∧ z.fault = s.fault ∧ Holds ρ u z)

private theorem fixed {i : Instr Nat} {o : Request Nat} {u : Bank}
    (first : Choice i) (step : ∀ c, ∃ r z, Instr.step e s i c = some (r,z) ∧
      o.Record e r z ∧ z.pc = s.pc+1 ∧ z.fault = s.fault ∧ Holds ρ u z) :
    Responds e ρ s i o u := by
  constructor
  · obtain ⟨r,z,h,_⟩ := step first
    exact ⟨_,_,_,h⟩
  · rintro r z ⟨c,h⟩
    obtain ⟨r',z',h',record,t⟩ := step c
    rw [h] at h'
    cases h'
    exact ⟨record,fun _ => t⟩

private theorem cancel_same {a' m' : Src Nat} {all : Bool} {r : StepOut L}
    {t : State} {n : Nat} {ws : List Val} (ha : s.val e a = t.val e a') (hm : s.val e m = t.val e m')
    (h : Instr.step e s (.tryCancel a m all) (n,ws) = some (r,z)) :
    z = s.adv ∧ Instr.step e t (.tryCancel a' m' all) (n,ws) = some (r,t.adv) := by
  simp only [Instr.step,ha,hm,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h ⊢
  obtain ⟨x,hx,y,hy,u,hu,q,hq,hv,hz⟩ := h
  exact ⟨hz.symm,x,hx,y,hy,u,hu,q,hq,hv,trivial⟩

private theorem multicast {x y : Nat} {all : Bool}
    (hb : Holds ρ b s) (ha : s.val e a = some x) (hm : s.val e m = some y)
    (legal : Legal e (.cancel x y all)) :
    Responds e ρ s (.tryCancel a m all) (.cancel x y all) b := by
  have ha' : s.val e a = e.start.val e (.imm x) := ha
  have hm' : s.val e m = e.start.val e (.imm y) := hm
  obtain ⟨⟨n,ws⟩,r,z,h⟩ := legal
  refine ⟨⟨(n,ws),_,_,(cancel_same ha'.symm hm'.symm h).2⟩,?_⟩
  rintro r z ⟨⟨n,ws⟩,h⟩
  obtain ⟨rfl,t⟩ := cancel_same ha' hm' h
  exact ⟨⟨_,t⟩,fun _ => ⟨rfl,rfl,hb.adv⟩⟩

private theorem scalar {x : Nat} {o : Strength Rd} {w : Win} {k d : Nat} {val : Term}
    (hb : Holds ρ b s) (ha : s.val e a = some x) (legal : Legal e (.load o w k d x (val.eval ρ))) :
    Responds e ρ s (.ld o w k [d] a) (.load o w k d x (val.eval ρ)) (b.insert d (some val)) := by
  obtain ⟨l,hl⟩ := legal
  constructor
  · have h : (Instr.step e s (.ld o w k [d] a) [(.num 0,0)]).isSome := by
      simp [Instr.step,loadStep,ha,hl,Loaded]
    obtain ⟨⟨r,z⟩,hz⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,_,_,hz⟩
  rintro r z ⟨cs,h⟩
  have he : e.elems w k 1 (s.num e a) = some [l] := by rwa [TState.num_of_val ha]
  obtain ⟨len,hv,hr,hz⟩ := Instr.step_ld h he
  rcases cs with _ | ⟨⟨v,n⟩,_|cs⟩ <;> simp at len
  subst r z
  have reg : (s.set d n).adv.regs d = some n := by simp [TState.set,TState.adv]
  refine ⟨⟨l,v,n,hl,hv _ List.mem_cons_self,rfl,reg⟩,fun returned => ⟨rfl,rfl,?_⟩⟩
  have ht : val.eval ρ = n := Option.some.inj (Eq.trans (Eq.symm returned) reg)
  exact (hb.set (fits_term.mpr ht) d).adv

theorem waiting {o : Rd} {c : Scope} {d : Nat} {q h : Src Nat} {x k y : Nat}
    (hb : Holds ρ b s) (ha : s.val e a = some x) (hk : s.val e q = some k)
    (hy : s.val e h = some y) (legal : Legal e (.wait o c x k)) :
    Responds e ρ s (.waitLoop o c d a .parity q [] d false (some h)) (.wait o c x k)
      (b.insert d (some (.lit 1))) := by
  obtain ⟨l,hl⟩ := legal
  apply fixed (.num 0,.num 0)
  rintro ⟨v,w⟩
  let p := Cond.parity (Phase.parity.odd k)
  refine ⟨⟨[[.acc ⟨l,.read (.strong .relaxed c) (.test p) v⟩],
            [.acc ⟨l,.read (.strong o c) (.wait p) w⟩]],[]⟩,
    (s.set d 1).adv,?_,⟨l,v,w,hl,rfl⟩,rfl,rfl,(hb.set (fits_term.mpr rfl) d).adv⟩
  simp only [Instr.step,ha,hk,hy,hl,Option.mapM,Option.bind_eq_bind,Option.bind_some]
  simp [iter,runBody,Exits,Guard.eval,TState.val,TState.set,guard,p]

theorem arrival {o : Strength (Rd × Wr)} {sp : Win} {d : Nat} {n k : Src Nat} {x y u : Nat}
    (hb : Holds ρ b s) (ha : s.val e a = some x) (hn : s.val e n = some y)
    (hk : s.val e k = some u) (legal : Legal e (.arrive o sp x y u)) :
    Responds e ρ s (.arrive o sp d a n k) (.arrive o sp x y u) (b.insert d none) := by
  obtain ⟨⟨l,hl⟩,c,hc⟩ := legal
  apply fixed (.num 0,0)
  rintro ⟨v,j⟩
  refine ⟨⟨[[.acc ⟨l,.rmw o (.mb c.val (u % 2^32 : Nat)) (some .ret) v⟩]],[]⟩,
    (s.set d (Phase.state v j)).adv,?_,⟨l,c,v,hl,hc,rfl⟩,rfl,rfl,(hb.set (fits_unknown _ _) d).adv⟩
  simp only [Instr.step,ha,hn,hk,hl,hc,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

private theorem seed {n : Src Nat} {x y : Nat}
    (hb : Holds ρ b s) (ha : s.val e a = some x) (hn : s.val e n = some y)
    (legal : Legal e (.init x y)) :
    Responds e ρ s (.mbInit a n) (.init x y) b := by
  obtain ⟨⟨l,hl⟩,c,hc⟩ := legal
  apply fixed ()
  rintro ⟨⟩
  refine ⟨⟨[[.acc ⟨l,.fresh c⟩]],[]⟩,s.adv,?_,⟨l,c,hl,hc,rfl⟩,rfl,rfl,hb.adv⟩
  simp only [Instr.step,ha,hn,hl,hc,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

private theorem atPeer {x y d : Nat} {val : Term} (hb : Holds ρ b s)
    (ha : s.val e a = some x) (hm : s.val e m = some y) (legal : e.mapa x y = some (val.eval ρ)) :
    Responds e ρ s (.mapa d a m) (.peer x y (val.eval ρ)) (b.insert d (some val)) := by
  apply fixed ()
  rintro ⟨⟩
  refine ⟨⟨[],[]⟩,(s.set d (val.eval ρ)).adv,?_,rfl,rfl,rfl,(hb.set (fits_term.mpr rfl) d).adv⟩
  simp [Instr.step,ha,hm,legal]

private theorem atStatus {x d k : Nat} {bit : Bool} (hb : Holds ρ b s)
    (ha : s.val e a = some x) (ht : x.testBit k = bit) :
    Responds e ρ s (.clcQuery d a k none) (.status x k bit)
      (b.insert d (some (.lit bit.toNat))) := by
  apply fixed ()
  rintro ⟨⟩
  refine ⟨⟨[],[]⟩,(s.set d bit.toNat).adv,?_,rfl,rfl,rfl,(hb.set (fits_term.mpr rfl) d).adv⟩
  simp [Instr.step, ha, ht]

private theorem atField {d k lo n : Nat} {t : Term} (hb : Holds ρ b s)
    (ha : s.val e a = some (t.eval ρ)) (ht : (t.eval ρ).testBit k = true) :
    Responds e ρ s (.clcQuery d a k (some (lo,n))) (.field (t.eval ρ) k)
      (b.insert d (some (.part t lo n))) := by
  apply fixed ()
  rintro ⟨⟩
  refine ⟨⟨[],[]⟩,(s.set d (bits (t.eval ρ) lo n)).adv,?_,rfl,rfl,rfl,(hb.set (fits_term.mpr rfl) d).adv⟩
  simp [Instr.step, ha, ht, guard]

set_option maxHeartbeats 1500000 in
private theorem responds {pc : Nat} {i : Instr Nat} {t : Request Term} {u : Bank}
    (hw : inp.window = e.window) (hs : Sound ρ inp.reduce) (hb : Holds ρ b s)
    (hi : issue inp pc i b = some (t,u)) (legal : Legal e (eval ρ t)) :
    Responds e ρ s i (eval ρ t) u := by
  cases i <;> try contradiction
  case ld o w k ds a =>
    rcases ds with _|⟨d,_|ds⟩ <;> try contradiction
    simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hi
    obtain ⟨x,hx,rfl,rfl⟩ := hi
    exact scalar hb (value hw hs hb hx) legal
  case clcQuery d a k fld =>
    rcases fld with _|⟨lo,n⟩ <;>
      simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at hi <;> obtain ⟨x,hx,rfl,rfl⟩ := hi
    · exact atStatus hb (value hw hs hb hx) legal
    · exact atField hb (value hw hs hb hx) legal
  case fence f =>
    cases hi
    apply fixed ()
    rintro ⟨⟩
    exact ⟨⟨[[.fence f]],[]⟩,s.adv,rfl,rfl,rfl,rfl,hb.adv⟩
  case mbInit =>
    simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hi
    obtain ⟨x,hx,y,hy,rfl,rfl⟩ := hi
    exact seed hb (value hw hs hb hx) (value hw hs hb hy) legal
  case arrive =>
    simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hi
    obtain ⟨x,hx,y,hy,z,hz,rfl,rfl⟩ := hi
    exact arrival hb (value hw hs hb hx) (value hw hs hb hy) (value hw hs hb hz) legal
  case waitLoop o c d a ph q body p pos hint =>
    cases ph <;> cases body <;> cases pos <;> cases hint <;> try contradiction
    simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hi
    obtain ⟨⟨⟩,hg,v,hv,x,hx,y,hy,rfl,rfl⟩ := hi
    obtain ⟨rfl,_⟩ := (Option.guard_eq_some' _).mp hg
    rw [hw] at hv
    obtain ⟨z,hz,_⟩ := hb.read (e := e) hs hv
    exact waiting hb (value hw hs hb hx) (value hw hs hb hy) hz legal
  case mapa =>
    simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hi
    obtain ⟨x,hx,y,hy,rfl,rfl⟩ := hi
    exact atPeer hb (value hw hs hb hx) (value hw hs hb hy) legal
  case tryCancel =>
    simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hi
    obtain ⟨x,hx,y,hy,rfl,rfl⟩ := hi
    exact multicast hb (value hw hs hb hx) (value hw hs hb hy) legal

theorem correct {stop : Nat → Nat → Bool} (hw : inp.window = e.window) (hs : Sound ρ inp.reduce) :
    Correct (config inp stop) e ρ (fun t => Legal e (eval ρ t)) (fun t => law e (eval ρ t)) := by
  intro s g i b t u hc he hf hb hi hl
  obtain ⟨can,next⟩ := responds hw hs hb hi hl
  have ok : Ready e s := can.valid hc he hf
  refine ⟨ok,fun r z h => ?_⟩
  obtain ⟨rec,k⟩ := next r z (took hc he hf (ok.valid h))
  refine ⟨rec,fun ha => ?_⟩
  obtain ⟨hp,hf',hu⟩ := k ha
  exact ⟨hp,hf'.trans hf,hu⟩

end Lachesis.Project.Request
