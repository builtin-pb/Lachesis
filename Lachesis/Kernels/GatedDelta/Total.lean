import Kernels.GatedDelta.Rows

/-! # Any two uses of a byte are in order

Two uses of one byte, one of which writes, stand in causality as their clocks say: by the chunk whose stage it is, and
within it by the turns of the roles. Only what one operation adds to it also reads at that same time. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' : Cue} {u u' : Use} {W W' : List Cue}

theorem state_roles : (roles.all fun r => (usesOf r .state).all fun x => (decide (r = .state) || decide (r = .second)) && Nat.beq x.2.2.j 0) = true := by decide +kernel
theorem value_first : ((usesOf .state .value ++ usesOf .loader .value).all fun x => Nat.beq x.2.2.j 0) = true := by decide +kernel

theorem Piece.state_role (p : Piece t i n W) (hc : c ∈ W) (hu : u ∈ c.uses) (z : u.zone = .state) : (role (wp t) = .state ∨ role (wp t) = .second) ∧ u.j = 0 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp state_roles _ (mem_roles (role (wp t)))) _ (z ▸ mem_usesOf p.mem hc hu)
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.beq_eq] using this

theorem Zone.rank_lt : (roles.all fun r => ([.key,.query,.value,.gate,.prod,.beta,.inverse,.weights,.output,.state,.mixed,.rounded,.kk,.solved,.rest,.decayed] : List Zone).all fun z => (usesOf r z).all fun x => Nat.blt (rank z r x.2.1.pos) 10000) = true := by decide +kernel

theorem Piece.rank_lt (p : Piece t i n W) (hc : c ∈ W) (hu : u ∈ c.uses) : rank u.zone (role (wp t)) c.pos < 10000 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp Zone.rank_lt _ (mem_roles (role (wp t)))) u.zone (by cases u.zone <;> decide)) _ (mem_usesOf p.mem hc hu)
  exact Nat.blt_eq.mp this

namespace Scene.Uses

/-- **A stage filled for a later chunk**: all that was done with it comes before. -/
theorem onward (B : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n W) (hc : c ∈ W) (p' : Piece t' i' n' W') (hc' : c' ∈ W')
    (hz : u.zone = u'.zone) (ht : t.1 = t'.1) (w : H.X.Writes e ∨ H.X.Writes e') (ne : e ≠ e') (st : (n+u.j)%u.zone.depth = (n'+u'.j)%u.zone.depth) (hn : n+u.j < n'+u'.j) : H.X.Cause e e' := by
  have wu : u.write = true ∨ u'.write = true := w.imp (U.writes ·) (U'.writes ·)
  by_cases hr : role (wp t) = role (wp t')
  · by_cases re : relayed u.zone = true
    · exact alone_refill hσ U U' p hc p' hc' hz hr ht ne w re hn st
    by_cases same : t = t'
    · subst same; exact (alone_next U U' p hc p' hc' hz w hn st (by simpa using re)).2
    · by_cases ex : role (wp t) = .inverse ∧ u.zone = .inverse
      · exact (rows B hσ U U' p hc p' hc' ex.1 (hr ▸ ex.1) ex.2 (hz ▸ ex.2) ht w ne same (by rw [ex.2] at st; exact st) hn.le (fun h => by omega)).2
      · exact (same (Piece.one H.setup p hc U.use p' hc' U'.use hz hr ht wu st ex U.cells U'.cells)).elim
  by_cases z : u.zone = .state
  · obtain ⟨r,j⟩ := p.state_role hc U.use z
    obtain ⟨r',j'⟩ := p'.state_role hc' U'.use (hz ▸ z)
    rcases r with r | r <;> rcases r' with r' | r'
    · exact (hr (r.trans r'.symm)).elim
    · exact (state_ahead hσ U U' p hc p' hc' z (hz ▸ z) r r' ht wu (by omega)).2
    · exact state_back hσ U U' p hc p' hc' z (hz ▸ z) r r' ht wu (by omega)
    · exact (hr (r.trans r'.symm)).elim
  by_cases ex : (u.zone,role (wp t),role (wp t')) ∈ [(Zone.value,Role.state,Role.loader),(.inverse,.second,.inverse)]
  · simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at ex
    rcases ex with ⟨a,r,r'⟩ | ⟨a,r,r'⟩
    · have m := mem_usesOf p.mem hc U.use
      have m' := mem_usesOf p'.mem hc' U'.use
      rw [r,a] at m; rw [r',← hz,a] at m'
      have j := Nat.eq_of_beq_eq_true (List.all_eq_true.mp value_first _ (List.mem_append_left _ m))
      have j' := Nat.eq_of_beq_eq_true (List.all_eq_true.mp value_first _ (List.mem_append_right _ m'))
      dsimp only at j j'
      rw [a,j,j'] at st
      exact value_back B hσ U U' p hc p' hc' a (hz ▸ a) r r' ht (by omega) st
    · exact inverse_back hσ U U' p hc p' hc' a (hz ▸ a) r r' ht wu hn (by rw [a] at st; exact st)
  · exact cross_next hσ U U' p hc p' hc' hz z hr ht wu hn st ex

/-- **At one chunk** the turns say it. -/
theorem same (B : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n W) (hc : c ∈ W) (p' : Piece t' i' n' W') (hc' : c' ∈ W')
    (hz : u.zone = u'.zone) (ht : t.1 = t'.1) (w : H.X.Writes e ∨ H.X.Writes e') (ne : e ≠ e') (hn : n+u.j = n'+u'.j) :
    rank u.zone (role (wp t)) c.pos < rank u.zone (role (wp t')) c'.pos ∧ H.X.Cause e e' ∨ rank u.zone (role (wp t')) c'.pos < rank u.zone (role (wp t)) c.pos ∧ H.X.Cause e' e ∨
      rank u.zone (role (wp t)) c.pos = rank u.zone (role (wp t')) c'.pos ∧ H.X.SameUnit e e' ∧ (H.X.operand? e = some .acc ∨ H.X.operand? e' = some .acc) := by
  have wu : u.write = true ∨ u'.write = true := w.imp (U.writes ·) (U'.writes ·)
  have st : (n+u.j)%u.zone.depth = (n'+u'.j)%u.zone.depth := by rw [hn]
  by_cases hr : role (wp t) = role (wp t')
  · by_cases same : t = t'
    · subst same
      exact (alone_same hσ U U' p hc p' hc' hz w ne hn).imp_right (.imp_right fun h => ⟨by rw [h.1],h.2⟩)
    · by_cases ex : role (wp t) = .inverse ∧ u.zone = .inverse
      · rw [← hr,ex.1,ex.2]
        rw [ex.2] at st
        rcases Nat.le_total c.pos c'.pos with le | le
        · have := rows B hσ U U' p hc p' hc' ex.1 (hr ▸ ex.1) ex.2 (hz ▸ ex.2) ht w ne same st hn.le fun _ => le
          exact .inl ⟨this.1 hn,this.2⟩
        · have := rows B hσ U' U p' hc' p hc (hr ▸ ex.1) ex.1 (hz ▸ ex.2) ex.2 ht.symm w.symm ne.symm (Ne.symm same) st.symm hn.ge fun _ => le
          exact .inr (.inl ⟨this.1 hn.symm,this.2⟩)
      · exact (same (Piece.one H.setup p hc U.use p' hc' U'.use hz hr ht wu st ex U.cells U'.cells)).elim
  by_cases z : u.zone = .state
  · obtain ⟨r,j⟩ := p.state_role hc U.use z
    obtain ⟨r',j'⟩ := p'.state_role hc' U'.use (hz ▸ z)
    rw [z]
    rcases r with r | r <;> rcases r' with r' | r'
    · exact (hr (r.trans r'.symm)).elim
    · rw [r,r']; exact .inl (state_ahead hσ U U' p hc p' hc' z (hz ▸ z) r r' ht wu (by omega))
    · rw [r,r']; exact .inr (.inl (state_ahead hσ U' U p' hc' p hc (hz ▸ z) z r' r ht.symm wu.symm (by omega)))
    · exact (hr (r.trans r'.symm)).elim
  rcases cross_same hσ U U' p hc p' hc' hz z hr ht wu hn with lt | h
  · have := cross_same hσ U' U p' hc' p hc hz.symm (hz ▸ z) (Ne.symm hr) ht.symm wu.symm hn.symm
    rw [← hz] at this
    exact .inr (.inl (this.resolve_left (Nat.lt_asymm lt)))
  · exact .inl h

/-- **Any two uses of a byte, one of which writes, are in order**, as the clock says. -/
theorem order (B : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (ha : u.alloc = false) (ha' : u'.alloc = false) (w : H.X.Writes e ∨ H.X.Writes e') (ne : e ≠ e') :
    clock (role (wp t)) n c.pos u < clock (role (wp t')) n' c'.pos u' ∧ H.X.Cause e e' ∨ clock (role (wp t')) n' c'.pos u' < clock (role (wp t)) n c.pos u ∧ H.X.Cause e' e ∨
      clock (role (wp t)) n c.pos u = clock (role (wp t')) n' c'.pos u' ∧ H.X.SameUnit e e' ∧ (H.X.operand? e = some .acc ∨ H.X.operand? e' = some .acc) := by
  have line {e t i n c u} (U : σ.Uses e l t i n c u) : (i,n,c) ∈ scriptOf t := by
    obtain ⟨r,_,_,_,A,-,-⟩ := U.spot
    rw [← hσ]; exact List.mem_iff_getElem?.mpr ⟨r,A.cue⟩
  obtain ⟨W,p,hc⟩ := piece_of (line U) U.use ha
  obtain ⟨W',p',hc'⟩ := piece_of (line U') U'.use ha'
  obtain ⟨o,ho⟩ := U.holds p hc ha
  obtain ⟨o',ho'⟩ := U'.holds p' hc' ha'
  obtain ⟨ht,hz,st,-⟩ := ho.same ho'
  have r1 := p.rank_lt hc U.use
  have r2 := p'.rank_lt hc' U'.use
  unfold clock
  rcases Nat.lt_trichotomy (n+u.j) (n'+u'.j) with lt | eq | gt
  · exact .inl ⟨by omega,onward B hσ U U' p hc p' hc' hz ht w ne st lt⟩
  · have := same B hσ U U' p hc p' hc' hz ht w ne eq
    rw [← hz,← eq]
    exact this.imp (.imp_left (Nat.add_lt_add_left · _)) (.imp (.imp_left (Nat.add_lt_add_left · _)) (.imp_left (congrArg _ ·)))
  · exact .inr (.inl ⟨by omega,onward B hσ U' U p' hc' p hc hz.symm ht.symm w.symm ne.symm (hz ▸ st.symm) gt⟩)

end Scene.Uses
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Uses.order
