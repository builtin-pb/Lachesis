import Kernels.GatedDelta.NumFlow

/-! # From an item of a path to the times of its accesses

An item between two waits stands at their chunk, between their cues. The script then says at which times it can touch a place. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {e : H.E} {l : Loc} {a : Nat} {x : Tree.Item}

namespace Scene

/-- The item `a` stands at a cue of the chunk `n` from `p₀` to `p₁`. -/
def During (σ : Scene H) (t : Thread k) (a n p₀ p₁ : Nat) : Prop := ∀ s, (σ.lines t)[σ.spot t a]? = some s → (∃ x, (σ.tags t)[a]? = some (some x) ∧ ¬Idle x) → s.2.1 = n ∧ p₀ ≤ s.2.2.pos ∧ s.2.2.pos ≤ p₁

theorem during {a₀ a₁ i₀ i₁ n : Nat} {c₀ c₁ : Cue} (h₀ : (σ.lines t)[σ.spot t a₀]? = some (i₀,n,c₀)) (h₁ : (σ.lines t)[σ.spot t a₁]? = some (i₁,n,c₁)) (l₀ : a₀ ≤ a) (l₁ : a ≤ a₁) : σ.During t a n c₀.pos c₁.pos := by
  intro s hs _
  have m := (σ.placed t).mono
  have A : s.2.1 = n ∧ c₀ = s.2.2 ∨ Before (i₀,n,c₀) s := by
    rcases Nat.lt_or_eq_of_le (m l₀) with h | h
    · exact .inr (σ.index h₀ hs h)
    · rw [h] at h₀; cases h₀.symm.trans hs; exact .inl ⟨rfl,rfl⟩
  have B : s.2.1 = n ∧ s.2.2 = c₁ ∨ Before s (i₁,n,c₁) := by
    rcases Nat.lt_or_eq_of_le (m l₁) with h | h
    · exact .inr (σ.index hs h₁ h)
    · rw [← h] at h₁; cases h₁.symm.trans hs; exact .inl ⟨rfl,rfl⟩
  unfold Before at A B
  dsimp only at A B
  rcases A with ⟨e,A⟩ | A <;> rcases B with ⟨e',B⟩ | B
  · rw [A,← B]; exact ⟨e,le_rfl,le_rfl⟩
  · rw [A]; omega
  · rw [← B]; omega
  · omega

theorem During.mono {n p₀ p₁ q₀ q₁ : Nat} (h : σ.During t a n p₀ p₁) (h₀ : q₀ ≤ p₀) (h₁ : p₁ ≤ q₁) : σ.During t a n q₀ q₁ := fun s hs i => by have := h s hs i; omega

end Scene

/-- Between the cues `p₀` and `p₁` the role's operations `how` touch the box `R` of the stage `j` of `z` only at ranks from `ρ` to `ρ'`. -/
def spots (role : Role) (z : Zone) (how : Option AsyncOp) (R : (Nat × Nat) × Nat × Nat) (p₀ p₁ j ρ ρ' : Nat) : Bool := (usesOf role z).all fun x =>
  Nat.blt x.2.1.pos p₀ || Nat.blt p₁ x.2.1.pos || !decide (x.2.2.how = how) || apartB z x.2.2.room R || !Nat.beq (x.2.2.j % z.depth) (j % z.depth) || Nat.beq x.2.2.j j && Nat.ble ρ (rank z role x.2.1.pos) && Nat.ble (rank z role x.2.1.pos) ρ'

namespace Scene

/-- **The time of an access** of an item. -/
theorem time {rc : Rec} {τ : Touch} (hσ : σ.lines = scriptOf) (Q : Touches H e t a rc τ) (us : τ.usual = true) {n p₀ p₁ j ρ ρ' : Nat} (D : σ.During t a n p₀ p₁) {z : Zone} {R : (Nat × Nat) × Nat × Nat}
    {rl : Role} (hr : role (wp t) = rl) (ok : spots rl z τ.how R p₀ p₁ j ρ ρ' = true) {r o : Nat} (hl : H.X.In e (z.loc t.1 (n+j) r o)) (hrow : r < 128) (ho : o < z.size) (hq : Within R r o) :
    ∃ T, σ.Timed e (z.loc t.1 (n+j) r o) T ∧ 10000*(n+j) + ρ ≤ T ∧ T ≤ 10000*(n+j) + ρ' := by
  subst hr
  have data : Data (z.loc t.1 (n+j) r o) := by
    unfold Zone.loc
    split
    · exact trivial
    · exact ⟨rfl,by unfold Zone.start; have : 1024 ≤ z.base := by rename_i h; revert h; cases z <;> decide
                    omega⟩
  obtain ⟨⟨i',n',c'⟩,x,u,A,hu,name,rfl⟩ := σ.names Q hl data
  have U : σ.Uses e (z.loc t.1 (n+j) r o) t i' n' c' u := ⟨hu,⟨_,_,_,_,A,Q,name⟩,hl⟩
  have ha : u.alloc = false := by have := name.1; rw [us] at this; simpa using this.symm
  obtain ⟨B,p,hc⟩ := U.piece hσ ha
  obtain ⟨r',o',W,e',ho',hr'⟩ := p.room hc hu ha (name.2.2.2.2 _ (by rw [← Q.bytes]; exact hl))
  obtain ⟨-,rfl,m,rfl,row⟩ := Zone.loc_same hrow ho hr' ho' e'
  obtain ⟨en,h0,h1⟩ := D _ A.cue ⟨_,A.tag,fun idle => by
    have r := (σ.item A.tag).symm.trans Q.here
    exact idle.2 _ (by rw [Option.some.inj r]; exact Q.mem) _ (by rw [← Q.bytes]; exact hl) data.seen⟩
  dsimp only at en h0 h1
  subst en
  have := List.all_eq_true.mp ok _ (mem_usesOf p.mem hc hu)
  have hh := name.2.1
  unfold Within at W hq
  have m' : u.j % u.zone.depth = j % u.zone.depth := Nat.ModEq.add_left_cancel' n' m.symm
  simp only [apartB,hh,m',Nat.beq_refl,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq,decide_true,Bool.not_true,Bool.false_eq_true,or_false] at this
  have key : u.j = j ∧ ρ ≤ rank u.zone (role (wp t)) c'.pos ∧ rank u.zone (role (wp t)) c'.pos ≤ ρ' := by
    rcases this with ((h | h) | (⟨h3,h | h⟩ | h) | h) | h
    · omega
    · omega
    · have := row h3; omega
    · have := row h3; omega
    · omega
    · omega
    · omega
  obtain ⟨rfl,k1,k2⟩ := key
  exact ⟨_,⟨⟨t,i',n',c',u,U,ha,rfl⟩⟩,by unfold clock; omega,by unfold clock; omega⟩

/-- An access of the thread's own in an item is an event. -/
theorem own_access {p j : Nat} {A : Access Loc Empty .thread} (hx : (σ.tags t)[a]? = some (some x)) (h : (x.recd.own[p]?).bind (·[j]?) = some (.acc A))
    (hm : A.op.writes = true ∨ A.op.reads = true) : ∃ e, H.X.ev e = .own t (t,a) p (.acc A) ∧ ∃ τ, Touches H e t a x.recd τ ∧ τ.how = none ∧ τ.fp = A.fp ∧ τ.usual = usual A.op := by
  obtain ⟨e,he⟩ := σ.here (t := t) (i := a) (p := p) (j := j) (z := .acc A) (by rw [ownAt,σ.item hx]; exact h)
  have notinit : ¬H.X.IsInit e := by rintro ⟨_,_,h⟩; rw [he] at h; cases h
  have mem : H.X.IsMemOp e := by
    have acc : H.X.acc? e = some ⟨.thread,A.op.mapR Empty.elim⟩ := by simp [Exec.acc?,he]
    have w : (A.op.mapR (Empty.elim : Empty → H.E)).writes = A.op.writes ∧ (A.op.mapR (Empty.elim : Empty → H.E)).reads = A.op.reads := by cases A.op <;> exact ⟨rfl,rfl⟩
    rcases hm with h | h
    · refine .inr ?_
      unfold Exec.Writes
      rw [he,acc]
      simpa [w.1] using h
    · refine .inl ?_
      unfold Exec.Reads
      rw [acc]
      simpa [w.2] using h
  obtain ⟨t',i,r,τ,Q⟩ := touch notinit mem
  have hn := Protocol.names H
  rcases Q.stands with ⟨p',j',b,nm,hb,rfl⟩ | ⟨u,j',b,nm,-,-⟩
  · have := Prog.ev_own hn nm (by rw [ownAt,Q.here]; exact hb)
    rw [he] at this
    cases this
    obtain rfl := Option.some.inj ((σ.item hx).symm.trans Q.here)
    exact ⟨e,he,_,Q,rfl,rfl,rfl⟩
  · obtain ⟨_,_,_,h,-⟩ := Prog.own_name hn he
    rw [nm] at h; cases h

private theorem same_op {R R' R'' : Type} {f : R → R''} {g : R' → R''} {o' : _root_.Lachesis.Op R .unit} {o : _root_.Lachesis.Op R' .unit} (h : o'.mapR f = o.mapR g) :
    (∀ n, o = .write .weak n → o' = .write .weak n) ∧ o'.rv? = o.rv? ∧ o'.writes = o.writes ∧ usual o' = usual o := by
  cases o <;> cases o' <;> simp only [Op.mapR,reduceCtorEq,Op.read.injEq,Op.write.injEq,Op.copy.injEq,Op.rmw.injEq] at h
  · obtain ⟨rfl,rfl,rfl⟩ := h; refine ⟨nofun,rfl,rfl,?_⟩; cases ‹Lachesis.Use .unit›; cases ‹Strength Rd› <;> rfl
  · obtain ⟨rfl,rfl⟩ := h; refine ⟨fun n h => ?_,rfl,rfl,?_⟩; · cases h; rfl
    rename_i s _; cases s <;> rfl
  · exact ⟨nofun,rfl,rfl,rfl⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h; exact ⟨nofun,rfl,rfl,rfl⟩

/-- An access of the unit that an item starts is an event. -/
theorem unit_access {u j : Nat} {A : Access Loc Nat .unit} {op : AsyncOp} (hx : (σ.tags t)[a]? = some (some x)) (h : (x.recd.unit[u]?).bind (·[j]?) = some A)
    (hs : (x.recd.own[0]?).bind (·[u]?) = some (.issue op)) (one : x.recd.unit.length ≤ 1) (hm : A.op.writes = true ∨ A.op.reads = true) :
    ∃ e s c, H.X.ev e = .unit s c ∧ c.fp = A.fp ∧ (∀ n, A.op = .write .weak n → c.op = .write .weak n) ∧ c.op.rv? = A.op.rv? ∧ c.op.writes = A.op.writes ∧
      ∃ τ, Touches H e t a x.recd τ ∧ τ.how = some op ∧ τ.fp = A.fp ∧ τ.usual = usual A.op := by
  obtain ⟨s0,hs0⟩ := σ.here (t := t) (i := a) (p := 0) (j := u) (z := .issue op) (by rw [ownAt,σ.item hx]; exact hs)
  obtain ⟨e,s,c,he,es,name,hc⟩ := H.units hs0 (σ.item hx) h (by rw [ownAt,σ.item hx]; exact hs)
  simp only [Access.mk.injEq] at hc
  have ops := same_op hc.2
  have acc : H.X.acc? e = some ⟨.unit,c.op⟩ := by simp [Exec.acc?,he]
  have mem : H.X.IsMemOp e := by
    rcases hm with h | h
    · refine .inr ?_
      unfold Exec.Writes
      rw [he,acc]
      simpa [ops.2.2.1] using h
    · refine .inl ?_
      unfold Exec.Reads
      rw [acc]
      simpa [show c.op.reads = A.op.reads by unfold Op.reads; rw [ops.2.1]] using h
  obtain ⟨t',i,r,τ,Q⟩ := touch (by rintro ⟨_,_,h⟩; rw [he] at h; cases h) mem
  have hn := Protocol.names H
  obtain ⟨t1,n1,u1,j1,r1,b1,nm,hr1,hb1,nms,eq1⟩ := Prog.unit_name hn he
  obtain ⟨n2,j2,e2,nm2,-⟩ := Prog.own_name hn es
  rw [nms] at nm2
  cases nm2
  cases e2
  obtain rfl := Option.some.inj ((σ.item hx).symm.trans hr1)
  rcases Q.stands with ⟨p',j',b,nm',-,-⟩ | ⟨u',j',b,nm',hb,rfl⟩
  · rw [nm] at nm'; cases nm'
  · rw [nm] at nm'
    cases nm'
    obtain rfl := Option.some.inj ((σ.item hx).symm.trans Q.here)
    obtain rfl := Option.some.inj (hb1.symm.trans hb)
    simp only [Access.mk.injEq] at eq1
    have ops1 := same_op eq1.2
    have ub : u = u1 := by
      have h1 : u < x.recd.unit.length := by obtain ⟨_,h,-⟩ := Option.bind_eq_some_iff.mp h; exact (List.getElem?_eq_some_iff.mp h).1
      have h2 : u1 < x.recd.unit.length := by obtain ⟨_,h,-⟩ := Option.bind_eq_some_iff.mp hb1; exact (List.getElem?_eq_some_iff.mp h).1
      omega
    subst ub
    refine ⟨e,s,c,he,hc.1,ops.1,ops.2.1,ops.2.2.1,_,Q,?_,eq1.1.symm.trans hc.1,ops1.2.2.2.symm.trans ops.2.2.2⟩
    dsimp only
    unfold Rec.starts
    rw [hs]

end Scene
end Lachesis.GatedDelta
