import Kernels.GatedDelta.CrossCheck.Zone0
import Kernels.GatedDelta.CrossCheck.Zone1
import Kernels.GatedDelta.CrossCheck.Zone2
import Kernels.GatedDelta.CrossCheck.Zone3
import Kernels.GatedDelta.CrossCheck.Zone4
import Kernels.GatedDelta.CrossCheck.Zone5
import Kernels.GatedDelta.CrossCheck.Zone6
import Kernels.GatedDelta.CrossCheck.Zone7

/-! # The order of two roles' uses, from the evaluation -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' : Cue} {u u' : Use} {B B' : List Cue}

theorem same_ok (z : Zone) (h : z ≠ .state) : sameOk z = true :=
  match z, h with
  | .state, h => (h rfl).elim
  | .key, _ => key_same
  | .query, _ => query_same
  | .value, _ => value_same
  | .gate, _ => gate_same
  | .prod, _ => prod_same
  | .beta, _ => beta_same
  | .inverse, _ => inverse_same
  | .weights, _ => weights_same
  | .output, _ => output_same
  | .mixed, _ => mixed_same
  | .rounded, _ => rounded_same
  | .kk, _ => kk_same
  | .solved, _ => solved_same
  | .rest, _ => rest_same
  | .decayed, _ => decayed_same
theorem next_ok (z : Zone) (h : z ≠ .state) : nextOk z = true :=
  match z, h with
  | .state, h => (h rfl).elim
  | .key, _ => key_next
  | .query, _ => query_next
  | .value, _ => value_next
  | .gate, _ => gate_next
  | .prod, _ => prod_next
  | .beta, _ => beta_next
  | .inverse, _ => inverse_next
  | .weights, _ => weights_next
  | .output, _ => output_next
  | .mixed, _ => mixed_next
  | .rounded, _ => rounded_next
  | .kk, _ => kk_next
  | .solved, _ => solved_next
  | .rest, _ => rest_next
  | .decayed, _ => decayed_next

theorem mem_roles (r : Role) : r ∈ roles := by cases r <;> decide

theorem mem_usesOf {r : Role} (hB : B ∈ texts r) (hc : c ∈ B) (hu : u ∈ c.uses) : (B,c,u) ∈ usesOf r u.zone :=
  List.mem_flatMap.mpr ⟨B,hB,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp⟩,rfl⟩⟩⟩

theorem pairsOf.get {z : Zone} {r r' : Role} {ok : Test} (h : pairsOf z r r' ok = true) (m : (B,c,u) ∈ usesOf r z) (m' : (B',c',u') ∈ usesOf r' z) (w : u.write = true ∨ u'.write = true) : ok B c u B' c' u' = true := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h _ m) _ m'
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at this
  rcases this with h | h
  · rcases w with w | w
    · rw [h.1] at w; cases w
    · rw [h.2] at w; cases w
  · exact h

/-- Every use of a piece is an ordinary one, and its rank is less than the clock's step. -/
theorem Piece.plain (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) : Scene.fit u = true ∧ rank u.zone (role (wp t)) c.pos < 10000 := by
  have e : (roles.all fun r => (texts r).all fun B => B.all fun c => c.uses.all fun u => Scene.fit u && Nat.blt (rank u.zone r c.pos) 10000) = true := by decide +kernel
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ (mem_roles (role (wp t)))) B p.mem) c hc) u hu
  simpa using this

/-! ## Windows of the pieces -/

theorem fore_sub {a : Nat} {p : Nat × Cue} (h : p ∈ fore B c a) : p ∈ window B a ∧ p.1 = a ∧ p.2.pos < c.pos := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  rw [List.mem_filter,List.mem_filter] at hx
  exact ⟨List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx.1.1,hx.2⟩,rfl⟩,rfl,Nat.le_of_ble_eq_true hx.1.2⟩

theorem window_at {a : Nat} {p : Nat × Cue} (h : p ∈ window B a) : p.1 = a := by obtain ⟨x,-,rfl⟩ := List.mem_map.mp h; rfl

theorem Piece.has_fore (hσ : σ.lines = scriptOf) {m a : Nat} (p : Piece t i (m+a) B) : σ.Has t m (fore B c a) := fun x hx => p.has hσ x (fore_sub hx).1

/-- An event is one record's. -/
theorem Stands.unique {a a' : Nat} {r r' : Rec} {τ τ' : Touch} (h : Stands H e t a r τ) (h' : Stands H e t' a' r' τ') : t = t' ∧ a = a' := by
  rcases h with ⟨p,j,x,h,-,-⟩ | ⟨p,j,x,h,-,-⟩ <;> rcases h' with ⟨p',j',x',h',-,-⟩ | ⟨p',j',x',h',-,-⟩ <;> rw [h] at h' <;> cases h' <;> exact ⟨rfl,rfl⟩

namespace Scene.Uses

/-- The piece in which a use stands. -/
theorem piece (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (ha : u.alloc = false) : ∃ B, Piece t i n B ∧ c ∈ B := by
  obtain ⟨r,a,x,τ,A,-,-⟩ := U.spot
  have := List.mem_of_getElem? A.cue
  rw [hσ] at this
  exact piece_of this U.use ha

theorem holds (U : σ.Uses e l t i n c u) (p : Piece t i n B) (hc : c ∈ B) (ha : u.alloc = false) : ∃ o, u.zone.Holds t.1 (n+u.j) o l := by
  obtain ⟨r,a,x,τ,-,T,N⟩ := U.spot
  exact p.holds hc U.use ha (N.2.2.2.2 l (by rw [← T.bytes]; exact U.at_))

theorem role_ne (h : role (wp t) ≠ role (wp t')) : e = e' → σ.Uses e l t i n c u → σ.Uses e' l t' i' n' c' u' → False := by
  rintro rfl U U'
  obtain ⟨r,a,x,τ,-,T,-⟩ := U.spot
  obtain ⟨r',a',x',τ',-,T',-⟩ := U'.spot
  exact h (by rw [(T.stands.unique T'.stands).1])

theorem fore_past {m a : Nat} (h : m+a < n' ∨ m+a = n' ∧ c = c') : ∀ p ∈ fore B c a, Before (0,m+p.1,p.2) (i',n',c') := by
  intro p hp
  obtain ⟨-,rfl,h2⟩ := fore_sub hp
  rcases h with h | ⟨h,rfl⟩
  · exact .inl h
  · exact .inr ⟨h,h2⟩

/-- **At one chunk** the uses of two roles stand in the order of their ranks. -/
theorem cross_same (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t' i' n' B') (hc' : c' ∈ B')
    (hz : u.zone = u'.zone) (ns : u.zone ≠ .state) (hr : role (wp t) ≠ role (wp t')) (ht : t.1 = t'.1) (w : u.write = true ∨ u'.write = true) (hn : n+u.j = n'+u'.j) :
    rank u.zone (role (wp t')) c'.pos < rank u.zone (role (wp t)) c.pos ∨ rank u.zone (role (wp t)) c.pos < rank u.zone (role (wp t')) c'.pos ∧ H.X.Cause e e' := by
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  rw [← hz] at m'
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (same_ok u.zone ns) _ (mem_roles (role (wp t)))) _ (mem_roles (role (wp t')))
  rw [Bool.or_eq_true,decide_eq_true_eq] at ok
  have ok := pairsOf.get (ok.resolve_left hr) m m' w
  unfold sameT at ok
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq] at ok
  refine ok.imp_right fun ok => ⟨ok.1,?_⟩
  exact Uses.later (m := n) (a := 0) (m' := n') (a' := 0) U U' ht (p.has hσ) (p'.has_fore hσ) (fore_past (.inr ⟨rfl,rfl⟩)) (p.plain hc U.use).1 (p'.plain hc' U'.use).1 (by rw [hz])
    (fun h => role_ne hr h U U') ok.2 (by rw [Nat.add_zero,Nat.add_zero,hn]) (by omega) (by simp)

/-- The state's pieces that use the other columns, and the products', are there at every chunk. -/
theorem _root_.Lachesis.GatedDelta.Piece.again (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) (ns : u.zone ≠ .state) (one : u.zone.depth = 1) {m : Nat} (hm : m < total k t.1) : ∃ i, Piece t i m B := by
  have none {r : Role} (h : ((texts r).all fun B => B.all fun c => c.uses.all fun u => !Nat.beq u.zone.depth 1) = true) (hr : role (wp t) = r) : False := by
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h B (hr ▸ p.mem)) c hc) u hu
    rw [one] at this; cases this
  have quiet {E : List Cue} (h : (E.all fun c => c.uses.all fun u => decide (u.zone = .state)) = true) (hB : B = E) : False := by
    subst hB
    exact ns (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c hc) u hu))
  obtain ⟨i',hi,h1,h2⟩ := task_of hm
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  cases p with
  | state r _ _ => exact ⟨i',.state r hi (by omega)⟩
  | second r _ _ => exact ⟨i',.second r hi (by omega)⟩
  | opening r _ => exact (quiet (by cases State.seat t == 0 <;> decide +kernel) rfl).elim
  | closing r _ => exact (quiet (by decide +kernel) rfl).elim
  | inverse r _ _ => exact (none (by decide +kernel) r).elim
  | first r _ _ => exact (none (by decide +kernel) r).elim
  | loader r _ _ => exact (none (by decide +kernel) r).elim
  | early r _ _ | fetch r _ _ | send r _ _ => exact (none (by decide +kernel) r).elim

/-- Such a piece's own chunk is one of the block's. -/
theorem _root_.Lachesis.GatedDelta.Piece.lt_total (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) (h : role (wp t) = .state → u.zone ≠ .state) : n < total k t.1 := by
  have := chunks_even k t.1 i
  cases p with
  | early r hi ha => have := task_end hi; omega
  | opening r hi => 
    have := List.all_eq_true.mp (List.all_eq_true.mp (show ((State.opening (State.seat t == 0)).all fun c => c.uses.all fun u => decide (u.zone = .state)) = true by cases State.seat t == 0 <;> decide +kernel) c hc) u hu
    exact (h r (of_decide_eq_true this)).elim
  | closing r hi =>
    have := List.all_eq_true.mp (List.all_eq_true.mp (show (State.closing.all fun c => c.uses.all fun u => decide (u.zone = .state)) = true by decide +kernel) c hc) u hu
    exact (h r (of_decide_eq_true this)).elim
  | _ => rename_i hi _; have := task_end hi; omega

/-- **At two chunks of a stage** the earlier one's use is first. -/
theorem cross_next (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t' i' n' B') (hc' : c' ∈ B')
    (hz : u.zone = u'.zone) (ns : u.zone ≠ .state) (hr : role (wp t) ≠ role (wp t')) (ht : t.1 = t'.1) (w : u.write = true ∨ u'.write = true) (hn : n+u.j < n'+u'.j)
    (stage : (n+u.j)%u.zone.depth = (n'+u'.j)%u.zone.depth) (ex : (u.zone,role (wp t),role (wp t')) ∉ [(Zone.value,Role.state,Role.loader),(.inverse,.second,.inverse)]) : H.X.Cause e e' := by
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  rw [← hz] at m'
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (next_ok u.zone ns) _ (mem_roles (role (wp t)))) _ (mem_roles (role (wp t')))
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have ok := pairsOf.get (ok.resolve_left (not_or.mpr ⟨hr,ex⟩)) m m' w
  have ne : e ≠ e' := fun h => role_ne hr h U U'
  split at ok
  · next one =>
    have small {t : Thread k} {i n : Nat} {B : List Cue} {c : Cue} {u : Use} (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) (one : u.zone.depth = 1) : u.j = 0 := by
      have e : (roles.all fun r => (texts r).all fun B => B.all fun c => c.uses.all fun u => !Nat.beq u.zone.depth 1 || Nat.beq u.j 0) = true := by decide +kernel
      have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ (mem_roles (role (wp t)))) B p.mem) c hc) u hu
      rw [one] at this; simpa using this
    have j := small p hc U.use one
    have j' := small p' hc' U'.use (hz ▸ one)
    have top := p'.lt_total hc' U'.use fun _ => hz ▸ ns
    obtain ⟨_,q⟩ := p.again hc U.use ns one (m := n+1) (by rw [ht]; omega)
    obtain ⟨_,q0⟩ := p'.again hc' U'.use (hz ▸ ns) (hz ▸ one) (m := n) (by omega)
    obtain ⟨_,q1⟩ := p'.again hc' U'.use (hz ▸ ns) (hz ▸ one) (m := n+1) (by omega)
    refine Uses.near (m := n) (a := 0) U U' ht (Lachesis.GatedDelta.Has.append (p.has (m := n) (a := 0) hσ) (q.has hσ)) (Lachesis.GatedDelta.Has.append (q0.has (m := n) (a := 0) hσ) (q1.has_fore hσ)) ?_ (p.plain hc U.use).1 (p'.plain hc' U'.use).1 (by rw [hz]) ne ok
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (by rw [window_at hx]; show n+0 < n'; omega)
    · exact fore_past ((Nat.lt_or_ge (n+1) n').imp_right fun _ => ⟨by omega,rfl⟩) x hx
  · exact Uses.later (m := n) (a := 0) (m' := n') (a' := 0) U U' ht (p.has hσ) (p'.has_fore hσ) (fore_past (.inr ⟨rfl,rfl⟩)) (p.plain hc U.use).1 (p'.plain hc' U'.use).1 (by rw [hz])
      ne ok stage (by omega) fun _ => hn

/-- The state's warps have a chunk's piece, and so have the products. -/
theorem _root_.Lachesis.GatedDelta.block_at (r : role (wp t) = .state) {m : Nat} (hm : m < total k t.1) : ∃ i, Piece t i m (State.block (ln t == 0)) := by
  obtain ⟨i,hi,h1,h2⟩ := task_of hm
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  exact ⟨i,.state r hi (by omega)⟩

theorem _root_.Lachesis.GatedDelta.Piece.of_second (p : Piece t i n B) (r' : role (wp t) = .second) : B = Second.block (decide (elected t)) := by
    cases p with
    | second _ _ _ => rfl
    | opening r _ | closing r _ => exact absurd (r'.symm.trans r) (by decide)
    | inverse r _ _ | state r _ _ | first r _ _ | loader r _ _ | early r _ _ | fetch r _ _ | send r _ _ => exact absurd (r'.symm.trans r) (by decide)

theorem _root_.Lachesis.GatedDelta.Piece.of_inverse (p : Piece t i n B) (r' : role (wp t) = .inverse) : B = Inverse.block (t.2/64) ∧ n%2 = 0 ∧ n < total k t.1 := by
    cases p with
    | inverse _ hi ha => have := prior_even k t.1 i; have := task_end hi; exact ⟨rfl,by omega,by omega⟩
    | opening r _ | closing r _ => exact absurd (r'.symm.trans r) (by decide)
    | state r _ _ | first r _ _ | second r _ _ | loader r _ _ | early r _ _ | fetch r _ _ | send r _ _ => exact absurd (r'.symm.trans r) (by decide)

/-- **The state's own uses and then the products'**, at one chunk or at a later one. -/
theorem state_ahead (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t' i' n' B') (hc' : c' ∈ B')
    (hz : u.zone = .state) (hz' : u'.zone = .state) (r : role (wp t) = .state) (r' : role (wp t') = .second) (ht : t.1 = t'.1) (w : u.write = true ∨ u'.write = true) (hn : n ≤ n') :
    rank .state .state c.pos < rank .state .second c'.pos ∧ H.X.Cause e e' := by
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  rw [hz,r] at m
  rw [hz',r'] at m'
  have ok := pairsOf.get ahead_ok m m' w
  unfold aheadT at ok
  simp only [Bool.and_eq_true,Nat.blt_eq] at ok
  have top := p'.lt_total hc' U'.use fun h => by rw [r'] at h; cases h
  obtain ⟨_,q⟩ := block_at (t := t) r (m := n) (by rw [ht]; omega)
  have ⟨_,q'⟩ : ∃ i, Piece t' i n B' := by
    obtain ⟨i',hi,h1,h2⟩ := task_of (show n < total k t'.1 by omega)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [p'.of_second r']
    exact ⟨i',.second r' hi (by omega)⟩
  refine ⟨ok.1.1,Uses.near (hint := links .state .state .second) (m := n) (a := 0) U U' ht (Lachesis.GatedDelta.Has.append (p.has (m := n) (a := 0) hσ) (q.has (m := n) (a := 0) hσ)) (q'.has_fore (m := n) (a := 0) hσ)
    (fore_past ((Nat.lt_or_ge (n+0) n').imp_right fun _ => ⟨by omega,rfl⟩)) (p.plain hc U.use).1 (p'.plain hc' U'.use).1 (by rw [hz,hz']) (fun h => role_ne (by rw [r,r']; decide) h U U') ?_⟩
  cases h : ln t == 0
  · exact ok.1.2
  · exact ok.2

/-- **The inverse behind the products' use** of the pair before. -/
theorem inverse_back (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t' i' n' B') (hc' : c' ∈ B')
    (hz : u.zone = .inverse) (hz' : u'.zone = .inverse) (r : role (wp t) = .second) (r' : role (wp t') = .inverse) (ht : t.1 = t'.1) (w : u.write = true ∨ u'.write = true) (hn : n+u.j < n'+u'.j)
    (stage : (n+u.j)%3 = (n'+u'.j)%3) : H.X.Cause e e' := by
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  rw [hz,r] at m
  rw [hz',r'] at m'
  have j : u.j = 0 := by
    have : ((usesOf .second .inverse).all fun x => Nat.beq x.2.2.j 0) = true := by decide +kernel
    simpa using List.all_eq_true.mp this _ m
  have j' : u'.j ≤ 1 := by
    have : ((usesOf .inverse .inverse).all fun x => Nat.ble x.2.2.j 1) = true := by decide +kernel
    simpa using List.all_eq_true.mp this _ m'
  have ne : e ≠ e' := fun h => role_ne (by rw [r,r']; decide) h U U'
  have ok := pairsOf.get late_ok m m' w
  unfold lateT at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with ok | ok
  · have past := past_ok
    rw [Bool.and_eq_true] at past
    simp only [Bool.not_eq_true'] at ok
    obtain ⟨p1,p2⟩ : _ ∧ _ := ⟨pairsOf.get past.1 m m' w,pairsOf.get past.2 m m' w⟩
    unfold pastT at p1 p2
    rw [Bool.or_eq_true,ok] at p1 p2
    have j0 : u'.j = 0 := by rw [Bool.or_eq_false_iff] at ok; have := Nat.ne_of_beq_eq_false ok.2; omega
    obtain ⟨eB,two⟩ := p'.of_inverse r'
    have at_ {a : Nat} (even : (n+a)%2 = 0) (lt : n+a < n') : ∃ i, Piece t' i (n+a) B' := by
      obtain ⟨i,hi,h1,h2⟩ := task_of (show n+a < total k t'.1 by omega)
      have := prior_even k t'.1 i
      obtain ⟨b,hb⟩ : ∃ b, n+a = GatedDelta.prior k t'.1 i + 2*b := ⟨(n+a-GatedDelta.prior k t'.1 i)/2,by omega⟩
      have := chunks_even k t'.1 i
      rw [hb,eB]
      exact ⟨i,.inverse r' hi (by omega)⟩
    have go {a : Nat} (even : (n+a)%2 = 0) (lt : n+a < n') (near : Link.near (links .inverse .second .inverse) (window B) (window B' a) (0,c.pos) u u' = true) : H.X.Cause e e' := by
      obtain ⟨_,q⟩ := at_ even lt
      exact Uses.near (m := n) (a := 0) U U' ht (p.has (m := n) (a := 0) hσ) (q.has hσ) (fun x hx => .inl (by rw [window_at hx]; exact lt)) (p.plain hc U.use).1 (p'.plain hc' U'.use).1 (by rw [hz,hz']) ne near
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact go (a := 2) (by omega) (by omega) (p2.resolve_left Bool.false_ne_true)
    · exact go (a := 1) (by omega) (by omega) (p1.resolve_left Bool.false_ne_true)
  · exact Uses.later (m := n) (a := 0) (m' := n') (a' := 0) U U' ht (p.has hσ) (p'.has_fore hσ) (fore_past (.inr ⟨rfl,rfl⟩)) (p.plain hc U.use).1 (p'.plain hc' U'.use).1 (by rw [hz,hz'])
      ne ok (by rw [hz]; exact stage) (by omega) fun _ => hn

end Scene.Uses
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Uses.cross_next
#print axioms Lachesis.GatedDelta.Scene.Uses.state_ahead
#print axioms Lachesis.GatedDelta.Scene.Uses.inverse_back
