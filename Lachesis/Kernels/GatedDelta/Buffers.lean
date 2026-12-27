import Kernels.GatedDelta.Stored

/-! # Every byte of the buffers is used well -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol Paths Ledger
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {i i' n n' : Nat} {e e' x y : H.E} {l : Loc} {b b' : Beat} {c c' : Cue} {u u' : Use}

/-- An ordinary access is a use of data. -/
theorem usual_data (us : ∃ op ∈ H.X.acc? e, GatedDelta.usual op.2 = true) : H.X.Data e := by
  obtain ⟨op,hop,us⟩ := us
  have hop := Option.mem_def.mp hop
  cases ev : H.X.ev e with
  | init => simp [Exec.acc?,ev] at hop
  | own t q p z =>
    cases z with
    | acc a =>
      obtain ⟨fp,op'⟩ := a
      simp only [Exec.acc?,ev,Option.some.injEq] at hop; subst hop
      cases op' with
      | write s v => cases s <;> first | exact .write ev | simp [Op.mapR,GatedDelta.usual] at us
      | read s u v => cases s <;> cases u <;> first | exact .read ev | simp [Op.mapR,GatedDelta.usual] at us
      | _ => simp [Op.mapR,GatedDelta.usual] at us
    | _ => simp [Exec.acc?,ev] at hop
  | unit s₀ a =>
    obtain ⟨fp,op'⟩ := a
    simp only [Exec.acc?,ev,Option.some.injEq] at hop; subst hop
    cases op' with
    | write s v => cases s <;> first | exact .unit_write ev | simp [GatedDelta.usual] at us
    | read s u v => cases s <;> cases u <;> first | exact .unit_read ev | simp [GatedDelta.usual] at us
    | copy q => exact .copy ev
    | rmw => simp [GatedDelta.usual] at us

theorem Of.cta (h : Of H e t i) : H.X.originCta e = (t.1 : Nat) := by
  have hc : H.X.cta t = (t.1 : Nat) := by obtain ⟨_,_,_,_,_,h,-⟩ := id H.graph; rw [h]; rfl
  rcases h with ⟨p,y,h⟩ | ⟨s,b,y,h,h'⟩
  · simp only [originCta,h,ctaOf,thOf]; exact hc
  · simp only [originCta,h,ctaOf,h',thOf]; exact hc

theorem Stands.of {r : Rec} {τ : Touch} (h : Stands H e t i r τ) : Of H e t i := by
  rcases h with ⟨p,j,a,h,-⟩ | ⟨u,j,a,h,-⟩
  · obtain ⟨y,hy⟩ := Protocol.named_own h; exact .inl ⟨p,y,hy⟩
  · have hv := Protocol.names H e
    rw [h,Prog.evAt] at hv
    obtain ⟨r,-,hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨b,-,hv⟩ := Option.map_eq_some_iff.1 hv
    cases ev : H.X.ev e <;> rw [ev] at hv <;> simp only [Event.mapE,reduceCtorEq,Event.unit.injEq] at hv
    obtain ⟨y,hy⟩ := Protocol.named_own hv.1.symm
    exact .inr ⟨_,_,y,ev,hy⟩

theorem History.homes (H : History k d) (l : Loc) : H.X.home l = l.home := by obtain ⟨_,_,_,_,_,_,_,_,h,-⟩ := id H.graph; rw [h]; rfl

namespace Scene.Uses
theorem usual_ (U : σ.Uses e l t i n c u) (ha : u.alloc = false) : ∃ op ∈ H.X.acc? e, GatedDelta.usual op.2 = true := by
  obtain ⟨_,_,_,_,_,T,N⟩ := U.spot
  exact T.usual (by rw [N.1,ha]; rfl)

/-- A block uses its own buffers. -/
theorem home (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (ha : u.alloc = false) : H.X.home l = (t.1 : Nat) ∧ H.X.space l ≠ .local := by
  obtain ⟨B,p,hc⟩ := U.piece hσ ha
  obtain ⟨o,ho⟩ := U.holds p hc ha
  cases z : u.zone.tensor with
  | true => obtain ⟨r,-,rfl⟩ := ho.cell z; rw [H.homes,H.graph.space]; exact ⟨rfl,nofun⟩
  | false => rw [ho.byte z]; have h := space_sm H t.1 o; exact ⟨h.2,by rw [h.1]; nofun⟩
end Scene.Uses

namespace Scene.Books.Moves
variable {K : σ.Books} (M : K.Moves b e t i)
include M

theorem special_ : H.X.obj e = true ∧ H.X.Reads e := by
  obtain ⟨n,v,h⟩ := M.ev
  rcases M.which with rfl | rfl <;> simp [Exec.obj,Exec.acc?,Exec.Reads,h,Op.mapR,Op.obj,Op.reads,Upd.obj]

theorem cell (h : H.X.In e l) : ∃ r < 128, ∃ o < 512, l = .cell t.1 r o := by
  obtain ⟨n,v,ev⟩ := M.ev
  have key : ∀ l ∈ rectangle t.1 0 128 512, ∃ r < 128, ∃ o < 512, l = .cell t.1 r o := fun l h => by
    obtain ⟨r,hr,o,ho,h⟩ := mem_rectangle.1 h
    exact ⟨r,hr,o,ho,by rw [h,Nat.zero_add]⟩
  generalize rectangle t.1 0 128 512 = fp at ev key
  rw [Exec.In,Exec.fp,ev] at h
  exact key l h

/-- Two of them are one, or in order. -/
theorem order_ (M' : K.Moves b' e' t' i') (hl : H.X.In e l) (hl' : H.X.In e' l) (ne : e ≠ e') : b = .take ∧ b' = .free ∧ H.X.Cause e e' ∨ b = .free ∧ b' = .take ∧ H.X.Cause e' e := by
  obtain ⟨r,-,o,-,rfl⟩ := M.cell hl
  obtain ⟨r',-,o',-,h⟩ := M'.cell hl'
  have hc : t.1 = t'.1 := Fin.ext (Loc.cell.inj h).1
  have sp : H.X.space (.cell t.1 r o) = .tmem := by rw [H.graph.space]; rfl
  obtain ⟨a1,a2,-⟩ := M.tame
  obtain ⟨b1,b2,-⟩ := M'.tame
  rcases M.order M' hc with ⟨h,-⟩ | ⟨h1,h2,c⟩ | ⟨h1,h2,c⟩
  · exact (ne h).elim
  · exact .inl ⟨h1,h2,c.on_cell hl hl' sp ne a1 b1 a2 b2⟩
  · exact .inr ⟨h1,h2,c.on_cell hl' hl sp ne.symm b1 a1 b2 a2⟩
end Scene.Books.Moves

namespace Scene.Books
variable (K : σ.Books) (hσ : σ.lines = scriptOf)
include K hσ

/-- What is taken was held by nobody. -/
theorem taken (he : (k.prog d).Executes H.runs H.X) (M : K.Moves .take e t i) : H.X.rv e = .unheld ∧ (H.X.wv e).obj = false := by
  have rv := H.ok.read_initial (r := e) (v := .unheld) M.special_.2 M.tame.2.2.1 ⟨_,M.tame.2.2.2.2 0 (by decide) 0 (by decide)⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain ⟨r,-,o,-,rfl⟩ := M.cell hl'
      obtain ⟨l',v,hv⟩ := hy
      simp only [Exec.In,Exec.fp,hv,List.mem_singleton] at hl
      subst hl
      rw [Exec.wv,hv]; exact he.initial_value hv)
    (fun {y l} hw hy hl hl' ne => by
      obtain ⟨r,-,o,-,rfl⟩ := M.cell hl'
      rcases K.touch_or hσ (show Data (.cell ..) from trivial) hy (.inr hw) hl with ⟨_,_,_,_,_,Y,ha⟩ | ⟨_,_,_,_,_,M',-⟩
      · rcases M.around hσ hl' Y ha (.inl hw) with ⟨-,h⟩ | ⟨h,-⟩
        · exact h
        · cases h
      · rcases M.order_ M' hl' hl ne.symm with ⟨-,-,h⟩ | ⟨h,-⟩
        · exact h
        · cases h)
  refine ⟨rv,?_⟩
  obtain ⟨n,v,h⟩ := M.ev
  obtain rfl : v = .unheld := by simpa [Exec.rv,Exec.acc?,h,Op.mapR,Op.rv?] using rv
  simp [Exec.wv,Exec.acc?,h,Op.mapR,Upd.eval,Val.obj]

/-- Before the cells are given back they are taken. -/
theorem taker (M : K.Moves .free e t i) (hl : H.X.In e l) : ∃ g j, K.Moves .take g t j ∧ g ≠ e ∧ H.X.In g l ∧ H.X.Cause g e := by
  obtain ⟨x,hx,sp⟩ := M.acts
  obtain ⟨j,lt,y,hy,sq⟩ := K.back M.warp hx sp (.inr (.inr ⟨rfl,rfl⟩))
  obtain ⟨g,G⟩ := K.moves hy sq (.inl rfl) M.lane
  obtain ⟨r,hr,o,ho,rfl⟩ := M.cell hl
  have ne : g ≠ e := by
    rintro rfl
    obtain ⟨_,_,h⟩ := G.ev; obtain ⟨_,_,h'⟩ := M.ev
    rw [h] at h'; simp at h'
  have lg := G.tame.2.2.2.2 r hr o ho
  refine ⟨g,j,G,ne,lg,?_⟩
  rcases G.order_ M lg hl ne with ⟨-,-,h⟩ | ⟨h,-⟩
  · exact h
  · cases h

/-- What is given back holds numbers. -/
theorem freed (he : (k.prog d).Executes H.runs H.X) (M : K.Moves .free e t i) : ∃ n, H.X.rv e = .num n := by
  refine (H.ok.wf.rv_wf e M.special_.2).number fun y l rf => ?_
  obtain ⟨wy,-,ly,le⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨g,j,G,ne,lg,cause⟩ := K.taker hσ M le
  by_cases iy : H.X.IsInit y
  · exact (H.ok.no_read_init rf iy G.tame.2.2.2.1 lg G.tame.2.2.1 ne cause).elim
  obtain ⟨r,-,o,-,rfl⟩ := M.cell le
  rcases K.touch_or hσ (show Data (.cell ..) from trivial) iy (.inr wy) ly with ⟨_,_,_,_,_,Y,ha⟩ | ⟨_,_,_,_,_,M',-⟩
  · obtain ⟨n,h⟩ := K.stored hσ he y (Y.usual_ ha) wy
    rw [h]; rfl
  · rcases M'.which with rfl | rfl
    · exact (K.taken hσ he M').2
    · have : y = e := by
        by_contra ne'
        rcases M'.order_ M ly le ne' with ⟨h,-⟩ | ⟨-,h,-⟩ <;> cases h
      subst this; exact (H.ok.rf_self rf iy).elim

/-- **Each byte of the buffers, in shared and in Tensor Memory, is used well.** -/
theorem protected_ (he : (k.prog d).Executes H.runs H.X) (hd : Data l) {done : Prop} : H.X.Protected l done := by
  have kinds {e : H.E} (hi : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) (hl : H.X.In e l) := K.touch_or hσ hd hi hm hl
  have num {e : H.E} (hi : ¬H.X.IsInit e) (hw : H.X.Writes e) (hl : H.X.In e l) : (H.X.wv e).obj = false ∨ ∃ t i, K.Moves .free e t i := by
    rcases kinds hi (.inr hw) hl with ⟨_,_,_,_,_,U,ha⟩ | ⟨_,_,_,_,_,M,-⟩
    · obtain ⟨n,h⟩ := K.stored hσ he e (U.usual_ ha) hw
      exact .inl (by rw [h]; rfl)
    · rcases M.which with rfl | rfl
      · exact .inl (K.taken hσ he M).2
      · exact .inr ⟨_,_,M⟩
  refine ⟨fun {a b} ne hw hm hi hi' hl hl' hu => .inr ?_,fun {r w} hr hi ho hl hw hl' => ?_,fun hf {e} hi hm hl op hop => ?_,fun {a b} hco adj ho hw hi hl hl' => ?_,fun _ {e} hi hm hl _ => ?_,fun _ {e} hr => ?_,fun _ _ {a} hw hi hl _ => ?_⟩
  · rcases kinds hi (.inr hw) hl with ⟨_,_,_,_,_,U,ha⟩ | ⟨_,_,_,_,_,M,-⟩
    · rcases kinds hi' hm hl' with ⟨_,_,_,_,_,V,hb⟩ | ⟨_,_,_,_,_,M,rfl⟩
      · rcases U.order K hσ V ha hb (.inl hw) ne with h | h | ⟨-,same,h⟩
        · exact .inl h.2
        · exact .inr (.inl h.2)
        · exfalso
          rcases h with h | h
          · rw [(U.tame hσ ha (.inl hw)).2.2.2 hw] at h; cases h
          · have := hu same; rw [h] at this; simp at this
      · exact (M.around hσ hl' U ha (.inl hw)).elim (fun h => .inr (.inl h.2)) fun h => .inl h.2
    · rcases kinds hi' hm hl' with ⟨_,_,_,_,_,V,hb⟩ | ⟨_,_,_,_,_,M',-⟩
      · obtain ⟨_,-,_,-,rfl⟩ := M.cell hl
        exact (M.around hσ hl V hb (hm.symm)).elim (fun h => .inl h.2) fun h => .inr (.inl h.2)
      · exact (M.order_ M' hl hl' ne).elim (fun h => .inl h.2.2) fun h => .inr (.inl h.2.2)
  · rcases kinds hi (.inl hr) hl with ⟨_,_,_,_,_,U,ha⟩ | ⟨_,_,_,_,_,M,-⟩
    swap
    · rw [M.special_.1] at ho; cases ho
    obtain ⟨x,_,_,_,_,_,X,hx,wx,-,cause⟩ := U.cover K hσ ha hr
    have ne : x ≠ r := by rintro rfl; exact U.silent ha hr wx
    have ix := (X.tame hσ hx (.inl wx)).2.2.1
    by_cases iw : H.X.IsInit w
    · exact .inr (.inr ⟨x,wx,X.at_,H.ok.wf.co_init _ _ iw wx ⟨l,hl',X.at_⟩ (by rintro rfl; exact ix iw),ne,cause⟩)
    rcases kinds iw (.inr hw) hl' with ⟨_,_,_,_,_,W,hb⟩ | ⟨_,_,_,_,_,M,rfl⟩
    · exact .inl (K.stored hσ he w (W.usual_ hb) hw)
    · rcases M.around hσ hl' X hx (.inl wx) with ⟨rfl,h⟩ | ⟨rfl,-⟩
      · exact .inr (.inr ⟨x,wx,X.at_,H.ok.co_of_cause hw wx ⟨_,hl',X.at_⟩ (M.ne X hx) h,ne,cause⟩)
      · rcases M.around hσ hl' U ha (.inr hr) with ⟨h,-⟩ | ⟨-,h⟩
        · cases h
        · exact .inr (.inl h)
  · rcases kinds hi hm hl with ⟨_,_,_,_,_,U,ha⟩ | ⟨_,_,_,_,_,M,-⟩
    · obtain ⟨ho,-,h⟩ := usual_data (U.usual_ ha)
      exact h op hop fun hr => hf.value H.ok hr ho
    · obtain ⟨n,v,ev⟩ := id M.ev
      simp only [Exec.acc?,ev,Option.mem_def,Option.some.injEq] at hop
      subst hop
      rcases M.which with rfl | rfl
      · obtain rfl : v = .unheld := by simpa [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?] using (K.taken hσ he M).1
        rfl
      · obtain ⟨m,h⟩ := K.freed hσ he M
        obtain rfl : v = .num m := by simpa [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?] using h
        rfl
  · rcases kinds hi (.inr hw.1) hl' with ⟨_,_,n₀,_,u',U,ha⟩ | ⟨_,_,_,_,_,M,-⟩
    swap
    · exact hw.2 M.special_.2
    by_cases ia : H.X.IsInit a
    · have start : H.X.wv a = k.init d l := by
        obtain ⟨l',v,hv⟩ := ia
        simp only [Exec.In,Exec.fp,hv,List.mem_singleton] at hl
        subst hl
        rw [Exec.wv,hv]; exact he.initial_value hv
      obtain ⟨B,p,hc⟩ := U.piece hσ ha
      obtain ⟨o,h⟩ := U.holds p hc ha
      cases z : u'.zone.tensor with
      | false => rw [start,h.byte z] at ho; cases ho
      | true =>
        obtain ⟨r,hr,rfl⟩ := h.cell z
        obtain ⟨g,s,j,G,hs,-⟩ := U.granted K hσ ha z
        have size : o < 512 := by
          have fits : u'.zone.base + u'.zone.size * u'.zone.depth ≤ 512 ∧ 0 < u'.zone.depth := by revert z; cases u'.zone <;> decide
          have := h.has
          unfold Zone.Has at this
          have := Nat.mul_le_mul_left u'.zone.size (Nat.succ_le_of_lt (Nat.mod_lt (n₀ + u'.j) fits.2))
          rw [Nat.mul_succ] at this
          omega
        have lg := G.tame.2.2.2.2 r hr o size
        rw [hs] at lg
        have wg := G.tame.2.2.2.1
        rcases G.around hσ (by rw [hs]; exact lg) (hs ▸ U) ha (.inl hw.1) with ⟨-,c⟩ | ⟨h,-⟩
        · exact adj g (H.ok.wf.co_init _ _ ia wg ⟨_,hl,lg⟩ (by rintro rfl; exact G.tame.2.2.1 ia)) (H.ok.co_of_cause wg hw.1 ⟨_,lg,hl'⟩ (G.ne U ha) c)
        · cases h
    rcases num ia (H.ok.wf.co_wf _ _ hco).1 hl with h | ⟨_,_,M⟩
    · rw [h] at ho; cases ho
    obtain ⟨_,-,_,-,rfl⟩ := M.cell hl
    rcases M.around hσ hl U ha (.inl hw.1) with ⟨h,-⟩ | ⟨-,h⟩
    · cases h
    · exact H.ok.co_cycle hco (H.ok.co_of_cause hw.1 (H.ok.wf.co_wf _ _ hco).1 ⟨_,hl',hl⟩ (M.ne U ha).symm h)
  · rcases kinds hi hm hl with ⟨_,_,_,_,_,U,ha⟩ | ⟨_,_,_,_,_,M,rfl⟩
    · exact (U.home hσ ha).2
    · rw [H.graph.space]; nofun
  · refine (hr.2.2.2 ?_).elim
    rcases kinds hr.not_init hr.1 hr.2.1 with ⟨_,_,_,_,_,U,ha⟩ | ⟨_,_,_,_,_,M,rfl⟩
    · obtain ⟨_,_,_,_,A,T,_⟩ := U.spot
      rw [(U.home hσ ha).1]
      exact T.stands.of.cta
    · obtain ⟨_,_,ev⟩ := M.ev
      rw [Of.cta (.inl ⟨_,_,ev⟩),H.homes]; rfl
  · rcases num hi hw hl with h | ⟨_,_,M⟩
    · cases h' : H.X.wv a <;> rw [h'] at h <;> first | rfl | cases h
    · obtain ⟨n,v,ev⟩ := id M.ev
      obtain ⟨m,h⟩ := K.freed hσ he M
      obtain rfl : v = .num m := by simpa [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?] using h
      simp only [Exec.wv,Exec.acc?,ev]; rfl

end Scene.Books
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.protected_
