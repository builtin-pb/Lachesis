import Kernels.GatedDelta.OneThread
import Kernels.GatedDelta.Warps

/-! # A buffer filled again

The loader's stages and the products of the gates are filled by copies, which are in no order of their own. The next filling
of a stage waits for the thread that has read it, and that thread has waited for the filling before. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' v : Thread k} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' : Cue} {u u' : Use} {B B' C : List Cue}

/-- The channel of a buffer. -/
def Zone.channel : Zone → Channel | .key => .key | .query => .query | .value => .value | _ => .beta

/-- A filling: behind the wait for the stage, and over at an arrival. -/
def filledT (x : Channel) (B : List Cue) (c : Cue) (u : Use) : Bool :=
  (B.any fun c₀ => decide (c₀.sync = .wait x true u.j 0) && Nat.blt c₀.pos c.pos) &&
  B.any fun c₁ => match c₁.sync with
    | .tell y false j 0 _ via => decide (y = x) && Nat.beq j u.j &&
        (decide (c₁ = c) && decide (u.how = some .bulkMb) && decide (via = some .bulkMb) || Nat.blt c.pos c₁.pos && decide (u.how = some .cpAsync) && decide (via = some .cpArrive))
    | _ => false

/-- A piece that waits for a stage's filling and then gives the stage back. -/
def handsT (x : Channel) (a : Nat) (C : List Cue) : Bool := C.any fun g₀ => decide (g₀.sync = .wait x false a 0) && C.any fun g₁ => Nat.blt g₀.pos g₁.pos && match g₁.sync with
  | .tell y true j 0 _ via => decide (y = x) && Nat.beq j a && (decide (via = none) || decide (via = some .commit) && C.any fun g => Nat.blt g₀.pos g.pos && Nat.blt g.pos g₁.pos && decide (g.sync = .fence (.restricted (.sharedCta false))))
  | _ => false

set_option maxRecDepth 100000 in
theorem filled_ok : ([.key,.query,.value,.beta] : List Zone).all (fun z => roles.all fun r => (usesOf r z).all fun x => !x.2.2.write || filledT z.channel x.1 x.2.1 x.2.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hands_ok : ((List.range 2).all fun a => handsT .key a (First.block true) && handsT .query a (First.block true) && handsT .beta a (Inverse.block 0)) = true ∧ handsT .value 0 (State.block true) = true := by decide +kernel

namespace Scene.Uses

/-- **Two fillings of one stage**, a third thread between them. -/
theorem refill (hσ : σ.lines = scriptOf) {x : Channel} (hx : ∀ i n, x.turn i n 0 = n / x.depth) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t' i' n' B') (hc' : c' ∈ B')
    (f : filledT x B c u = true) (f' : filledT x B' c' u' = true) (ne : e ≠ e') (one : u.how = u'.how) (z : u.zone.tensor = false) (z' : u'.zone.tensor = false)
    {iv m a : Nat} (q : Piece v iv m C) (h : handsT x a C = true) (hv : t.1 = v.1) (hv' : v.1 = t'.1) (hm : m+a = n+u.j) (hn : n+u.j < n'+u'.j) (st : (n+u.j)%x.depth = (n'+u'.j)%x.depth) : H.X.Cause e e' := by
  obtain ⟨-,f⟩ := Bool.and_eq_true_iff.mp f
  obtain ⟨f',-⟩ := Bool.and_eq_true_iff.mp f'
  obtain ⟨c₁,h₁,f⟩ := List.any_eq_true.mp f
  obtain ⟨c₀,h₀,f'⟩ := List.any_eq_true.mp f'
  obtain ⟨g₀,hg₀,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq] at f' h
  obtain ⟨w₀,h⟩ := h
  obtain ⟨g₁,hg₁,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨lg,h⟩ := h
  obtain ⟨st₁,via,sync₁,f⟩ : ∃ st via, c₁.sync = .tell x false u.j 0 st via ∧ (c₁ = c ∧ u.how = some .bulkMb ∧ via = some .bulkMb ∨ c.pos < c₁.pos ∧ u.how = some .cpAsync ∧ via = some .cpArrive) := by
    split at f
    · next e => simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.beq_eq,Nat.blt_eq,and_assoc] at f; exact ⟨_,_,by rw [e,f.1,f.2.1],f.2.2⟩
    · cases f
  obtain ⟨st₂,via',sync₂,h⟩ : ∃ st via, g₁.sync = .tell x true a 0 st via ∧ (via = none ∨ via = some .commit ∧ ∃ g ∈ C, g₀.pos < g.pos ∧ g.pos < g₁.pos ∧ g.sync = .fence (.restricted (.sharedCta false))) := by
    split at h
    · next e => simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.beq_eq,Nat.blt_eq,and_assoc,List.any_eq_true] at h; exact ⟨_,_,by rw [e,h.1,h.2.1],h.2.2⟩
    · cases h
  have at_ {t : Thread k} {i n : Nat} {B : List Cue} {c : Cue} (p : Piece t i n B) (h : c ∈ B) : ∃ r : Nat, (σ.lines t)[r]? = some (i,n,c) := by rw [hσ]; exact List.mem_iff_getElem?.mp (p.lines h)
  obtain ⟨r₁,hr₁⟩ := at_ p h₁
  obtain ⟨r₀,hr₀⟩ := at_ p' h₀
  obtain ⟨q₀,hq₀⟩ := at_ q hg₀
  obtain ⟨q₁,hq₁⟩ := at_ q hg₁
  have quick : ∀ op, u'.how = some op → op.tcgen05 = false := by
    intro op h
    rcases f with ⟨-,e,-⟩ | ⟨-,e,-⟩ <;> rw [← one,e] at h <;> cases h <;> rfl
  have less : (n+u.j)/x.depth < (n'+u'.j)/x.depth := by
    have h1 := Nat.div_add_mod (n+u.j) x.depth
    have h2 := Nat.div_add_mod (n'+u'.j) x.depth
    rw [← st] at h2
    by_contra ge
    have := Nat.mul_le_mul_left x.depth (Nat.le_of_not_lt ge)
    omega
  refine Uses.relay (v := v) U U' hv hv' (p.plain hc U.use).1 (p'.plain hc' U'.use).1 ne (by rw [one]) z z' quick hr₁ sync₁ (w := x.word false (n+u.j)) (m := x.turn i (n+u.j) 0) (p := st₁.of t) (by simp only [Line.tick,sync₁,Sync.tick]; rfl) (fun {r} hr => ?_)
    hq₀ (m' := x.turn i (n+u.j) 0 + 1) (by simp only [Line.tick,w₀,Sync.tick,Channel.take,hm,hx]; rfl) (Nat.lt_succ_self _) hq₁ sync₂ (w' := x.word true (n'+u'.j)) (μ := x.turn i (n+u.j) 0) (p' := st₂.of v)
    (by simp only [Line.tick,sync₂,Sync.tick,Channel.give,hm,hx,Channel.word,st]) (index_lt hq₀ hq₁ (.inr ⟨rfl,lg⟩)) ?_ hr₀ (μ' := x.turn i' (n'+u'.j) 0) (by simp only [Line.tick,f'.1,Sync.tick,Channel.take]; rfl) (by rw [hx,hx]; exact less)
    (fun hr => index_lt hr₀ hr (.inr ⟨rfl,f'.2⟩))
  · rcases f with ⟨rfl,e1,rfl⟩ | ⟨lt,e1,rfl⟩ <;> rw [e1]
    · refine .copy ?_
      rcases Nat.lt_trichotomy r r₁ with h | h | h
      · have := index hr hr₁ h; unfold Before at this; omega
      · exact h
      · have := index hr₁ hr h; unfold Before at this; omega
    · exact .feed (index_lt hr hr₁ (.inr ⟨rfl,lt⟩))
  · rcases h with rfl | ⟨rfl,g,hg,l1,l2,sg⟩
    · exact .own rfl
    · obtain ⟨r,hr⟩ := at_ q hg
      exact .commit rfl (index_lt hq₀ hr (.inr ⟨rfl,l1⟩)) (index_lt hr hq₁ (.inr ⟨rfl,l2⟩)) hr sg

end Scene.Uses

/-- The chunk whose stage a use names is one of the block's. -/
theorem Piece.stage_lt (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) (h : role (wp t) = .state → u.zone ≠ .state) : n+u.j < total k t.1 := by
  have e : (roles.all fun r => (texts r).all fun B => B.all fun c => c.uses.all fun u => match r with | .inverse | .first => Nat.ble u.j 1 | .output => true | _ => Nat.beq u.j 0) = true := by decide +kernel
  have j := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ (mem_roles (role (wp t)))) B p.mem) c hc) u hu
  have lt := p.lt_total hc hu h
  have ev := prior_even k t.1 i
  have cv := chunks_even k t.1 i
  have js (a b : Nat) : ∀ c ∈ Output.fetchCues a b, ∀ u ∈ c.uses, u.j = b := by simp [Output.fetchCues,Output.entry]
  have js' : ∀ c ∈ Output.sendCues, ∀ u ∈ c.uses, u.j = 0 := by simp [Output.sendCues,Output.leaving]
  have te := task_end p.within.1
  cases p with
  | early _ hi ha => rw [js _ _ c hc u hu]; omega
  | fetch _ hi ha => rw [js _ _ c hc u hu]; omega
  | send _ hi ha => rw [js' c hc u hu]; omega
  | inverse r _ _ | first r _ _ => rw [r] at j; simp at j; omega
  | opening r _ | closing r _ | state r _ _ | second r _ _ | loader r _ _ => rw [r] at j; simp at j; omega

/-- A pair's piece at every chunk. -/
theorem pair_at (hr : role (wp t) = .inverse ∨ role (wp t) = .first) {m : Nat} (hm : m < total k t.1) :
    ∃ i, Piece t i (2*(m/2)) (if role (wp t) = .inverse then Inverse.block (t.2/64) else First.block (decide (elected t))) := by
  obtain ⟨i,hi,h1,h2⟩ := task_of hm
  have ev := prior_even k t.1 i
  have cv := chunks_even k t.1 i
  refine ⟨i,?_⟩
  rw [show 2*(m/2) = prior k t.1 i + 2*((m - prior k t.1 i)/2) by omega]
  rcases hr with r | r
  · rw [ite_eq_left r]; exact .inverse r hi (by omega)
  · rw [ite_eq_right (by rw [r]; decide)]; exact .first r hi (by omega)

namespace Scene.Uses

/-- **One role's fillings of a stage**, one chunk after another. -/
theorem alone_refill (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t' i' n' B') (hc' : c' ∈ B')
    (hz : u.zone = u'.zone) (hr : role (wp t) = role (wp t')) (ht : t.1 = t'.1) (ne : e ≠ e') (w : H.X.Writes e ∨ H.X.Writes e') (re : relayed u.zone = true) (hn : n+u.j < n'+u'.j) (st : (n+u.j)%u.zone.depth = (n'+u'.j)%u.zone.depth) : H.X.Cause e e' := by
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  rw [← hr,← hz] at m'
  have wu : u.write = true ∨ u'.write = true := w.imp (U.writes ·) (U'.writes ·)
  -- whoever fills it only fills it, by one kind of copy
  have only : u.write = true ∧ u'.write = true ∧ u.how = u'.how ∧ u.zone.tensor = false ∧ role (wp t) ≠ .state := by
    have e : (([.key,.query,.value,.beta] : List Zone).all fun z => roles.all fun r => pairsOf z r r fun _ _ u _ _ u' => u.write && u'.write && decide (u.how = u'.how) && !u.zone.tensor && decide (r ≠ .state)) = true := by decide +kernel
    have := pairsOf.get (List.all_eq_true.mp (List.all_eq_true.mp e u.zone (by revert re; cases u.zone <;> decide)) _ (mem_roles (role (wp t)))) m m' wu
    simpa [and_assoc] using this
  have f {B c} {v : Use} (h : (B,c,v) ∈ usesOf (role (wp t)) u.zone) (w : v.write = true) : filledT u.zone.channel B c v = true := by
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp filled_ok u.zone (by revert re; cases u.zone <;> decide)) _ (mem_roles (role (wp t)))) _ h
    dsimp only at this
    rwa [w] at this
  have lt : n+u.j < total k t.1 := p.stage_lt hc U.use fun h => (only.2.2.2.2 h).elim
  have dp : u.zone.channel.depth = u.zone.depth := by revert re; cases u.zone <;> decide
  have go {v : Thread k} {iv b a : Nat} {C : List Cue} (q : Piece v iv b C) (h : handsT u.zone.channel a C = true) (hv : v.1 = t.1) (hm : b+a = n+u.j) : H.X.Cause e e' :=
    refill hσ (by intro i n; revert re; cases u.zone <;> first | (intro h; cases h; done) | (intro _; rfl)) U U' p hc p' hc' (f m only.1) (f m' only.2.1) ne only.2.2.1 only.2.2.2.1 (hz ▸ only.2.2.2.1) q h hv.symm (hv.trans ht) hm hn (by rw [dp]; exact st)
  have seat {w l : Nat} := H.setup.seated t.1 (w := w) (l := l)
  have two : (n+u.j)%2 ∈ List.range 2 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hands := List.all_eq_true.mp hands_ok.1 _ two
  simp only [Bool.and_eq_true] at hands
  have products (z : u.zone = .key ∨ u.zone = .query) : H.X.Cause e e' := by
    obtain ⟨v,vc,vw,vl⟩ := seat (w := 8) (l := k.leader t.1 8 full % 32) (by decide) (Nat.mod_lt _ (by decide))
    have rv : role (wp v) = .first := by rw [vw]; rfl
    obtain ⟨iv,q⟩ := pair_at (.inr rv) (m := n+u.j) (by rw [vc]; exact lt)
    rw [ite_eq_right (by rw [rv]; decide),decide_eq_true (show elected v by unfold elected; rw [vc,vw,vl])] at q
    exact go (a := (n+u.j)%2) q (by rcases z with z | z <;> rw [z]; exacts [hands.1.1,hands.1.2]) vc (by omega)
  generalize ez : u.zone = z at re
  cases z <;> first | cases re; done | skip
  · exact products (.inl ez)
  · exact products (.inr ez)
  · obtain ⟨v,vc,vw,vl⟩ := seat (w := 4) (l := 0) (by decide) (by decide)
    obtain ⟨iv,q⟩ := block_at (t := v) (by rw [vw]; rfl) (m := n+u.j) (by rw [vc]; exact lt)
    rw [vl] at q
    exact go (a := 0) q (by rw [ez]; exact hands_ok.2) vc (by omega)
  · obtain ⟨v,vc,vw,vl⟩ := seat (w := 0) (l := 0) (by decide) (by decide)
    have rv : role (wp v) = .inverse := by rw [vw]; rfl
    obtain ⟨iv,q⟩ := pair_at (.inl rv) (m := n+u.j) (by rw [vc]; exact lt)
    rw [ite_eq_left rv,show v.2.val/64 = 0 by unfold wp at vw; omega] at q
    exact go (a := (n+u.j)%2) q (by rw [ez]; exact hands.2) vc (by omega)

end Scene.Uses
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Uses.alone_refill
