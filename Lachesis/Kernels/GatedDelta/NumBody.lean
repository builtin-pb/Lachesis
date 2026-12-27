import Kernels.GatedDelta.NumOps

/-! # A chunk of a thread's path, among the items of its records

`Body`: the thread did the list of actions `as` at the items `at_ 0`, `at_ 1`, …, and `G` is what its registers held in the end. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k}

/-- The places of what a list has, in order. -/
theorem places {α : Type} (L : List (Option α)) : ∃ f : Nat → Nat, Monotone f ∧ (∀ {q : Nat} {x : α}, (L.filterMap id)[q]? = some x → L[f q]? = some (some x)) ∧
    (∀ {i : Nat} {x : α}, L[i]? = some (some x) → ∃ q, f q = i ∧ (L.filterMap id)[q]? = some x) ∧
    ∀ {q q' : Nat} {x x' : α}, (L.filterMap id)[q]? = some x → (L.filterMap id)[q']? = some x' → f q = f q' → q = q' := by
  induction L with
  | nil => exact ⟨fun _ => 0,fun _ _ _ => le_rfl,by simp,by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨f,m,h,back,inj⟩ := ih
    cases a with
    | none =>
      refine ⟨fun q => f q + 1,fun _ _ h => Nat.succ_le_succ (m h),fun {q x} hx => by simpa using h hx,fun {i x} hx => ?_,fun {q q' x x'} h1 h2 e => inj (by simpa using h1) (by simpa using h2) (by simpa using e)⟩
      cases i with
      | zero => simp at hx
      | succ i => obtain ⟨q,e,h⟩ := back (i := i) (by simpa using hx); exact ⟨q,by beta_reduce; rw [e],by simpa using h⟩
    | some a =>
      refine ⟨fun | 0 => 0 | q+1 => f q + 1,?_,fun {q x} hx => ?_,fun {i x} hx => ?_,fun {q q' x x'} h1 h2 e => ?_⟩
      · rintro (_|a) (_|b) h
        · exact le_rfl
        · exact Nat.zero_le _
        · omega
        · exact Nat.succ_le_succ (m (by omega))
      · cases q with
        | zero => simpa using hx
        | succ q => simpa using h (q := q) (by simpa using hx)
      · cases i with
        | zero => exact ⟨0,rfl,by simpa using hx⟩
        | succ i => obtain ⟨q,e,h⟩ := back (i := i) (by simpa using hx); exact ⟨q+1,by simp only [e],by simpa using h⟩
      · cases q with
        | zero => cases q' with
          | zero => rfl
          | succ q' => exact absurd e (Nat.succ_ne_zero _).symm
        | succ q => cases q' with
          | zero => exact absurd e (Nat.succ_ne_zero _)
          | succ q' => exact congrArg _ (inj (by simpa using h1) (by simpa using h2) (Nat.succ.inj e))

namespace Scene

structure Body (σ : Scene H) (t : Thread k) (m : Nat) (as : List Code) (F G : Nat → Nat) (at_ : Nat → Nat) : Prop where
  mono : Monotone at_
  strict : ∀ {q q' : Nat}, q < q' → q' < as.length → at_ q < at_ q'
  does : ∀ {q pc : Nat} {o : Op}, as[q]? = some (.op pc o) → ∃ x, σ.Does t (at_ q) pc o G x ∧ x.m = m + meets (as.take q)
  /-- The other items are of lines that make no record. -/
  runs : ∀ {q : Nat} {ps drop : List Nat}, as[q]? = some (.run ps drop) → ∃ x, (σ.tags t)[at_ q]? = some (some x) ∧ x.recd = ⟨[],[]⟩
  /-- Between two of them there is no other. -/
  whole : ∀ {q q' i : Nat} {x : Tree.Item}, q ≤ q' → q' < as.length → at_ q ≤ i → i ≤ at_ q' → (σ.tags t)[i]? = some (some x) → ∃ r, q ≤ r ∧ r ≤ q' ∧ at_ r = i
  keeps : ∀ r, r ∉ as.flatMap Code.outs → G r = F r
  /-- The lines' equations, but for those that change a register in place. -/
  steady : ∀ {bad : List Nat}, (settle bad (as.map Code.shape)).1 = true → ∀ q ∈ (as.map Code.shape).flatMap Stretch.ps, q ∉ bad → eqAt G q

/-- The path of a thread through a list of actions is its body. -/
theorem body {n m : Nat} {q : Tree} {F : Nat → Nat} {as : List Code} {xs₁ xs₂ : List Tree.Item} {bad : List Nat} (e : (σ.tags t).filterMap id = xs₁ ++ xs₂)
    (p : Tree.Trace m (Tree.acts (env k d t) t as F fun _ => q) xs₂ n .done) (ok : (settle bad (as.map Code.shape)).1 = true) : ∃ G at_, σ.Body t m as F G at_ := by
  obtain ⟨ys,zs,m₁,G,rfl,R,-⟩ := p.ran
  obtain ⟨f,mf,hf,back,inj⟩ := places (σ.tags t)
  have len := R.length
  have get {q : Nat} (h : q < as.length) : (List.filterMap id (σ.tags t))[xs₁.length+q]? = ys[q]? := by
    rw [e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)]
  have item {q : Nat} (h : q < as.length) : ∃ x, ys[q]? = some x ∧ (σ.tags t)[f (xs₁.length+q)]? = some (some x) := by
    have := List.getElem?_eq_getElem (show q < ys.length by omega)
    exact ⟨_,this,hf ((get h).trans this)⟩
  refine ⟨G,fun q => f (xs₁.length + q),fun _ _ h => mf (by omega),fun {q q'} l h => ?_,fun {q pc o} hq => ?_,fun {q ps drop} hq => ?_,fun {q q' i x} le lt h0 h1 hx => ?_,fun r hr => R.keeps hr,fun ok q hq nb => R.steady ok q hq nb⟩
  · obtain ⟨y,hy,-⟩ := item (show q < as.length by omega)
    obtain ⟨y',hy',-⟩ := item h
    refine Nat.lt_of_le_of_ne (mf (by omega)) fun e => ?_
    have := inj ((get (by omega)).trans hy) ((get h).trans hy') e; omega
  obtain ⟨x,F₁,h1,h2,h3,h4,h5,h6,h7⟩ := R.acted ok hq
  refine ⟨x,⟨hf ?_,h3,h4,h5,F₁,h6,h7⟩,h2⟩
  rw [e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1
  · obtain ⟨x,h,e⟩ := R.still hq
    exact ⟨x,hf ((get (List.getElem?_eq_some_iff.mp hq).1).trans h),e⟩
  · obtain ⟨r,rfl,hr⟩ := back hx
    obtain ⟨y,hy,-⟩ := item (show q < as.length by omega)
    obtain ⟨y',hy',-⟩ := item lt
    have g1 : xs₁.length+q ≤ r := by
      by_contra c
      have := inj hr ((get (by omega)).trans hy) (Nat.le_antisymm (mf (by omega)) h0); omega
    have g2 : r ≤ xs₁.length+q' := by
      by_contra c
      have := inj hr ((get lt).trans hy') (Nat.le_antisymm h1 (mf (by omega))); omega
    exact ⟨r-xs₁.length,by omega,by omega,by congr 1; omega⟩

/-- **Between two cues that a list of actions meets** stands what is done between them. -/
theorem Body.during {m i n : Nat} {as : List Code} {F G : Nat → Nat} {at_ : Nat → Nat} (B : σ.Body t m as F G at_) {q q₀ q₁ pc₀ pc₁ : Nat} {o₀ o₁ : Op} {c₀ c₁ : Cue} {b₀ b₁ : MbOp}
    (h₀ : as[q₀]? = some (.op pc₀ o₀)) (h₁ : as[q₁]? = some (.op pc₁ o₁)) (hc₀ : (i,n,c₀) ∈ σ.lines t) (hc₁ : (i,n,c₁) ∈ σ.lines t)
    (t₀ : ∀ F, (o₀.action (env k d t) t pc₀ F).tick = some b₀) (t₁ : ∀ F, (o₁.action (env k d t) t pc₁ F).tick = some b₁)
    (s₀ : c₀.sync.tick t i n = some b₀) (s₁ : c₁.sync.tick t i n = some b₁) (l₀ : q₀ ≤ q) (l₁ : q ≤ q₁) : σ.During t (at_ q) n c₀.pos c₁.pos := by
  obtain ⟨x₀,D₀,-⟩ := B.does h₀
  obtain ⟨x₁,D₁,-⟩ := B.does h₁
  obtain ⟨r₀,g₀⟩ := List.mem_iff_getElem?.mp hc₀
  obtain ⟨r₁,g₁⟩ := List.mem_iff_getElem?.mp hc₁
  have a₀ := σ.anchor D₀.tag (by rw [D₀.act]; exact t₀ _) g₀ s₀
  have a₁ := σ.anchor D₁.tag (by rw [D₁.act]; exact t₁ _) g₁ s₁
  exact Scene.during (by rw [a₀]; exact g₀) (by rw [a₁]; exact g₁) (B.mono l₀) (B.mono l₁)

/-! ## By the lines of the text -/

/-- The first line of an action, and its meetings. -/
def _root_.Lachesis.GatedDelta.Code.mark : Code → Nat × Nat
  | .run ps _ => (ps.headD 0,0)
  | .op pc o => (pc,o.meets)

/-- The meetings before a line. -/
def _root_.Lachesis.GatedDelta.ahead_ (pc : Nat) (l : List (Nat × Nat)) : Nat := ((l.filter fun x => Nat.blt x.1 pc).map Prod.snd).sum

/-- The lines come in the order of the text. -/
def _root_.Lachesis.GatedDelta.rising : List (Nat × Nat) → Bool
  | x :: y :: l => Nat.blt x.1 y.1 && rising (y :: l)
  | _ => true

theorem _root_.Lachesis.GatedDelta.rising_get {l : List (Nat × Nat)} (h : rising l = true) : l.Pairwise fun x y => x.1 < y.1 := by
  have trans : ∀ {l : List (Nat × Nat)}, rising l = true → l.IsChain fun x y => x.1 < y.1 := by
    intro l
    induction l with
    | nil => intro _; exact .nil
    | cons x l ih =>
      cases l with
      | nil => intro _; exact .singleton _
      | cons y l => intro h; rw [rising,Bool.and_eq_true,Nat.blt_eq] at h; exact .cons_cons h.1 (ih h.2)
  exact List.isChain_iff_pairwise.mp (trans h)

theorem _root_.Lachesis.GatedDelta.Code.at_mem {pc : Nat} {o : Op} : ∀ {as : List Code}, Code.at_ pc as = some o → Code.op pc o ∈ as
  | [], h => by cases h
  | .run .. :: as, h => .tail _ (at_mem (as := as) h)
  | .op q o' :: as, h => by
    unfold Code.at_ at h
    cases e : Nat.beq q pc with
    | true => rw [e] at h; cases h; rw [Nat.eq_of_beq_eq_true e]; exact .head _
    | false => rw [e] at h; exact .tail _ (at_mem (as := as) h)

/-- The meetings before an action, by its line. -/
theorem ahead_meets {as : List Code} (up : rising (as.map Code.mark) = true) {q pc : Nat} {o : Op} (h : as[q]? = some (.op pc o)) : meets (as.take q) = ahead_ pc (as.map Code.mark) := by
  have key : ∀ {l : List Code} {q : Nat}, (l.map Code.mark).Pairwise (fun x y => x.1 < y.1) → (l.map Code.mark)[q]? = some (pc,o.meets) → meets (l.take q) = ahead_ pc (l.map Code.mark) := by
    intro l
    induction l with
    | nil => intro q _ h; simp at h
    | cons a l ih =>
      intro q P h
      rw [List.map_cons] at P h
      rw [List.pairwise_cons] at P
      cases q with
      | zero =>
        obtain e : a.mark = _ := Option.some.inj h
        unfold ahead_
        rw [List.map_cons,List.filter_eq_nil_iff.mpr]
        · rfl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [e]; simp
          · have := P.1 x hx; rw [e] at this; dsimp only at this; simp; omega
      | succ q =>
        have h : (l.map Code.mark)[q]? = some (pc,o.meets) := h
        have lt := P.1 _ (List.mem_of_getElem? h)
        have ih := ih P.2 h
        unfold ahead_ at ih ⊢
        rw [List.take_succ_cons,List.map_cons,List.filter_cons_of_pos (by simpa using lt),List.map_cons,List.sum_cons,← ih]
        cases a <;> rfl
  exact key (rising_get up) (by rw [List.getElem?_map,h]; rfl)

/-- The places of a rising list are in the order of the lines. -/
theorem line_up {as : List Code} (up : rising (as.map Code.mark) = true) {q q' pc pc' : Nat} {o o' : Op} (h : as[q]? = some (.op pc o)) (h' : as[q']? = some (.op pc' o')) (l : q < q') : pc < pc' := by
  have get {q pc : Nat} {o : Op} (h : as[q]? = some (.op pc o)) : (as.map Code.mark)[q]? = some (pc,o.meets) := by rw [List.getElem?_map,h]; rfl
  obtain ⟨u,e⟩ := List.getElem?_eq_some_iff.mp (get h)
  obtain ⟨u',e'⟩ := List.getElem?_eq_some_iff.mp (get h')
  have := List.pairwise_iff_getElem.mp (rising_get up) q q' u u' l
  rwa [e,e'] at this
theorem line_lt {as : List Code} (up : rising (as.map Code.mark) = true) {q q' pc pc' : Nat} {o o' : Op} (h : as[q]? = some (.op pc o)) (h' : as[q']? = some (.op pc' o')) (l : pc < pc') : q < q' := by
  rcases lt_trichotomy q q' with g | rfl | g
  · exact g
  · cases h.symm.trans h'; omega
  · have := line_up up h' h g; omega

/-- **What stands between two cues**, by the lines. -/
theorem Body.stands {m i n : Nat} {as : List Code} {F G : Nat → Nat} {at_ : Nat → Nat} (B : σ.Body t m as F G at_) (up : rising (as.map Code.mark) = true) {pc pc₀ pc₁ : Nat} {o o₀ o₁ : Op} {c₀ c₁ : Cue} {b₀ b₁ : MbOp}
    (h : .op pc o ∈ as) (h₀ : .op pc₀ o₀ ∈ as) (h₁ : .op pc₁ o₁ ∈ as) (hc₀ : (i,n,c₀) ∈ σ.lines t) (hc₁ : (i,n,c₁) ∈ σ.lines t)
    (t₀ : ∀ F, (o₀.action (env k d t) t pc₀ F).tick = some b₀) (t₁ : ∀ F, (o₁.action (env k d t) t pc₁ F).tick = some b₁)
    (s₀ : c₀.sync.tick t i n = some b₀) (s₁ : c₁.sync.tick t i n = some b₁) (l₀ : pc₀ ≤ pc) (l₁ : pc ≤ pc₁) :
    ∃ a x, σ.Does t a pc o G x ∧ σ.During t a n c₀.pos c₁.pos ∧ x.m = m + ahead_ pc (as.map Code.mark) := by
  have P := rising_get up
  obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨q₀,hq₀⟩ := List.mem_iff_getElem?.mp h₀
  obtain ⟨q₁,hq₁⟩ := List.mem_iff_getElem?.mp h₁
  have get {q pc : Nat} {o : Op} (h : as[q]? = some (.op pc o)) : (as.map Code.mark)[q]? = some (pc,o.meets) := by rw [List.getElem?_map,h]; rfl
  have order {q q' pc pc' : Nat} {o o' : Op} (h : as[q]? = some (.op pc o)) (h' : as[q']? = some (.op pc' o')) (l : pc ≤ pc') : q ≤ q' := by
    by_contra c
    obtain ⟨u,e⟩ := List.getElem?_eq_some_iff.mp (get h)
    obtain ⟨u',e'⟩ := List.getElem?_eq_some_iff.mp (get h')
    have := List.pairwise_iff_getElem.mp P q' q u' u (by omega)
    rw [e,e'] at this; dsimp only at this; omega
  obtain ⟨x,D,hm⟩ := B.does hq
  refine ⟨_,x,D,B.during hq₀ hq₁ hc₀ hc₁ t₀ t₁ s₀ s₁ (order hq₀ hq l₀) (order hq hq₁ l₁),?_⟩
  rw [hm]
  congr 1
  exact ahead_meets up hq

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.body
#print axioms Lachesis.GatedDelta.Scene.Body.stands
