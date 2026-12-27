import Kernels.GatedDelta.NumPlace

/-! # The steps of the lane that issues the products

The elected lane does each step of a list at an item of its own. A product stands at the cue of its step: between two
cues that a thread meets, as many products are done as the script has. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {i n : Nat}

/-- What the item of an act is. -/
def Act.Did (t : Thread k) (i n : Nat) (x : Tree.Item) : Act → Prop
  | .product depth j y => ∃ u v, x.recd = (y ((n+j) % depth)).record t.1 u v
  | a => x.act.tick = a.tick i n

theorem Act.first {a : Act} {q : Tree} {m n' : Nat} {xs : List Tree.Item} (p : Tree.Trace m (a.tree t.1 i n q) xs n' .done) :
    ∃ x ys m', xs = x :: ys ∧ a.Did t i n x ∧ Tree.Trace m' q ys n' .done := by
  cases a with
  | product depth j y => cases p with | cons h eff good rest => exact ⟨_,_,_,rfl,⟨_,_,eff⟩,rest⟩
  | await x back j u => cases p with | cons h eff good rest => exact ⟨_,_,_,rfl,by unfold Act.Did; rw [h]; rfl,rest⟩
  | commit x back j u seat => cases p with | cons h eff good rest => exact ⟨_,_,_,rfl,by unfold Act.Did; rw [h]; rfl,rest⟩
  | fence f => cases p with | cons h eff good rest => exact ⟨_,_,_,rfl,by unfold Act.Did; rw [h]; rfl,rest⟩

/-- **The elected lane's steps**, among the items of its path. -/
theorem Step.items (el : elected t) {q : Tree} {n' : Nat} : ∀ {ss : List Step} {m : Nat} {xs : List Tree.Item}, Tree.Trace m (ss.foldr (Step.tree t i n) q) xs n' .done →
    ∃ f : Nat → Nat, StrictMono f ∧ ∀ {a : Nat} {s : Step}, ss[a]? = some s → ∃ x, xs[f a]? = some x ∧ s.act.Did t i n x
  | [], _, _, _ => ⟨id,strictMono_id,by simp⟩
  | s :: ss, m, xs, p => by
    obtain ⟨c,x,ys,m',e,hx,p⟩ : ∃ c x ys m', xs.drop c = x :: ys ∧ s.act.Did t i n x ∧ Tree.Trace m' (ss.foldr (Step.tree t i n) q) ys n' .done := by
      obtain ⟨vote,a⟩ := s
      cases vote with
      | none => obtain ⟨x,ys,m',e,h,p⟩ := Act.first p; exact ⟨0,x,ys,m',e,h,p⟩
      | some pc =>
        have p : Tree.Trace m (Tree.elect t pc (if elected t then a.tree t.1 i n _ else _)) xs n' .done := p
        rw [ite_eq_left el] at p
        cases p with
        | cons h eff good rest => obtain ⟨x,ys,m',e,h,p⟩ := Act.first rest; exact ⟨1,x,ys,m',e,h,p⟩
    obtain ⟨f,mf,hf⟩ := Step.items el p
    have at_ (b : Nat) : xs[c+b]? = (x :: ys)[b]? := by rw [← e,List.getElem?_drop]
    refine ⟨fun | 0 => c+0 | a+1 => c+(f a+1),?_,fun {a s'} h => ?_⟩
    · refine strictMono_nat_of_lt_succ fun a => ?_
      cases a with
      | zero => dsimp only; omega
      | succ a => have : f a < f (a+1) := mf (Nat.lt_succ_self a); dsimp only; omega
    · cases a with
      | zero => cases h; exact ⟨x,at_ 0,hx⟩
      | succ a => obtain ⟨z,h1,h2⟩ := hf (by simpa using h); exact ⟨z,(at_ _).trans h1,h2⟩

namespace Scene

/-- The thread did the steps at the items `at_ 0`, `at_ 1`, …; each has its cue in the script. -/
structure Walked (σ : Scene H) (t : Thread k) (i n : Nat) (ss : List Step) (at_ : Nat → Nat) : Prop where
  mono : ∀ {a b : Nat}, a < b → b < ss.length → at_ a < at_ b
  item : ∀ {a : Nat} {s : Step}, ss[a]? = some s → ∃ x, (σ.tags t)[at_ a]? = some (some x) ∧ s.act.Did t i n x
  cue : ∀ {a : Nat} {s : Step}, ss[a]? = some s → (i,n,s.act.cue (a+1)) ∈ σ.lines t

theorem _root_.Lachesis.GatedDelta.Step.cues_mem : ∀ {ss : List Step} {pos a : Nat} {s : Step}, ss[a]? = some s → s.act.cue (pos+a) ∈ Step.cues true pos ss
  | [], _, _, _, h => by simp at h
  | s' :: ss, pos, a, s, h => by
    rw [Step.cues]
    cases a with
    | zero => cases h; simp
    | succ a => rw [show pos+(a+1) = pos+1+a by omega]; exact List.mem_append_right _ (Step.cues_mem (by simpa using h))

theorem walked (el : elected t) {ss : List Step} {q : Tree} {m n' : Nat} {xs₁ xs₂ : List Tree.Item} (e : (σ.tags t).filterMap id = xs₁ ++ xs₂)
    (p : Tree.Trace m (ss.foldr (Step.tree t i n) q) xs₂ n' .done) (cue : ∀ c ∈ Step.cues true 1 ss, (i,n,c) ∈ σ.lines t) : ∃ at_, σ.Walked t i n ss at_ := by
  obtain ⟨f,mf,hf⟩ := Step.items el p
  obtain ⟨g,mg,hg,-,inj⟩ := places (σ.tags t)
  have get (a : Nat) : ((σ.tags t).filterMap id)[xs₁.length + a]? = xs₂[a]? := by rw [e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  have item {a : Nat} {s : Step} (h : ss[a]? = some s) := hf h
  refine ⟨fun a => g (xs₁.length + f a),fun {a b} lt hb => ?_,fun {a s} h => ?_,fun {a s} h => cue _ (by rw [Nat.add_comm]; exact Step.cues_mem h)⟩
  · obtain ⟨x,hx,-⟩ := hf (List.getElem?_eq_getElem hb)
    obtain ⟨y,hy,-⟩ := hf (List.getElem?_eq_getElem (lt.trans hb))
    refine Nat.lt_of_le_of_ne (mg (by have := mf lt; omega)) fun e => ?_
    have := inj ((get _).trans hy) ((get _).trans hx) e
    have := mf lt; omega
  · obtain ⟨x,hx,h⟩ := hf h
    exact ⟨x,hg ((get _).trans hx),h⟩

/-- In the role's texts what writes from `p` to `q` are the cues from `r` on, `m` of them. -/
def _root_.Lachesis.GatedDelta.only (rl : Role) (p q r m : Nat) : Bool := (texts rl).all fun B => B.all fun c => c.uses.all fun u =>
  !u.write || u.alloc || Nat.blt c.pos p || Nat.blt q c.pos || Nat.ble r c.pos && Nat.blt c.pos (r+m)

/-- The product of an item: what it reads and what it writes. -/
theorem did_reads {a : Nat} {x : Tree.Item} {y : Slice} {u : Told} {v : Pick} (hx : (σ.tags t)[a]? = some (some x)) (e : x.recd = y.record t.1 u v) {q : Nat} {fp : List Loc} {o : AsyncOperand}
    (h : (y.reads t.1)[q]? = some (fp,o)) : ∃ e, σ.Did e t a (some y.issued) fp ∧ H.X.Reads e ∧ H.X.rv e = u.unit 0 q := by
  obtain ⟨e',s,c,he,-,-,hv,-,τ,hQ⟩ := σ.unit_access hx (u := 0) (j := q) (op := y.issued) (A := ⟨fp,.read .weak (.feed o) (u.unit 0 q)⟩) (by
    have lt := (List.getElem?_eq_some_iff.mp h).1
    rw [e]; simp only [Slice.record,List.getElem?_cons_zero,Option.bind_some]
    rw [List.getElem?_append_left (by simpa using lt)]; simp [List.getElem?_zipIdx,h]) (by rw [e]; rfl) (by rw [e]; exact le_rfl) (.inr rfl)
  have acc : H.X.acc? e' = some ⟨.unit,c.op⟩ := by simp [Exec.acc?,he]
  exact ⟨e',⟨_,τ,hQ⟩,by unfold Exec.Reads; rw [acc]; simpa using (show c.op.reads = true by change c.op.rv?.isSome = true; rw [hv]; rfl),by unfold Exec.rv; rw [acc,Option.bind_some,hv]; rfl⟩

theorem did_writes {a : Nat} {x : Tree.Item} {y : Slice} {u : Told} {v : Pick} (hx : (σ.tags t)[a]? = some (some x)) (e : x.recd = y.record t.1 u v) :
    ∃ e, σ.Did e t a (some y.issued) (y.dCells t.1) ∧ H.X.Writes e ∧ H.X.wv e = .num ((y.words t.1 u v).foldr (fun w acc => w + 2^32*acc) 0) := by
  obtain ⟨e',s,c,he,-,ho,-,-,τ,hQ⟩ := σ.unit_access hx (u := 0) (j := (y.reads t.1).length) (op := y.issued) (A := ⟨y.dCells t.1,.write .weak _⟩) (by
    rw [e]; simp only [Slice.record,List.getElem?_cons_zero,Option.bind_some]
    rw [List.getElem?_append_right (by simp)]; simp; rfl) (by rw [e]; rfl) (by rw [e]; exact le_rfl) (.inl rfl)
  have ho := ho _ rfl
  have acc : H.X.acc? e' = some ⟨.unit,c.op⟩ := by simp [Exec.acc?,he]
  exact ⟨e',⟨_,τ,hQ⟩,by unfold Exec.Writes; rw [he,acc]; simp [ho,Op.writes],by unfold Exec.wv; rw [he,acc,ho]; rfl⟩

/-- **Each product stands at its step's cue.** -/
theorem Walked.pins (hσ : σ.lines = scriptOf) {ss : List Step} {at_ : Nat → Nat} (W : σ.Walked t i n ss at_) {p q r m : Nat} {s₀ s₁ : Step} {o₀ o₁ : MbOp}
    (h₀ : ss[p]? = some s₀) (h₁ : ss[q]? = some s₁) (t₀ : s₀.act.tick i n = some o₀) (t₁ : s₁.act.tick i n = some o₁) (pr : p < r) (rq : r+m ≤ q)
    {depth j : Nat} {y : Nat → Nat → Slice} (mid : ∀ a < m, ∃ v, ss[r+a]? = some ⟨v,.product depth j (y a)⟩) (ok : only (role (wp t)) (p+1) (q+1) (r+1) m = true) :
    ∀ a < m, σ.During t (at_ (r+a)) n (r+a+1) (r+a+1) := by
  have q_lt := (List.getElem?_eq_some_iff.mp h₁).1
  have anchor {a : Nat} {s : Step} {o : MbOp} (h : ss[a]? = some s) (e : s.act.tick i n = some o) : (σ.lines t)[σ.spot t (at_ a)]? = some (i,n,s.act.cue (a+1)) := by
    obtain ⟨x,hx,dx⟩ := W.item h
    obtain ⟨g,hg⟩ := List.mem_iff_getElem?.mp (W.cue h)
    have : σ.spot t (at_ a) = g := σ.anchor hx (o := o) (by
      cases hs : s.act <;> rw [hs] at dx e <;> first | exact dx.trans e | cases e) hg (by
      cases hs : s.act <;> rw [hs] at e <;> first | exact e | cases e)
    rw [this]; exact hg
  have A₀ := anchor h₀ t₀
  have A₁ := anchor h₁ t₁
  have pos_ (a : Act) (b : Nat) : (a.cue b).pos = b := by cases a <;> rfl
  -- each is between the two, at a cue that writes
  have each : ∀ a < m, ∃ s, (σ.lines t)[σ.spot t (at_ (r+a))]? = some s ∧ s.2.1 = n ∧ r+1 ≤ s.2.2.pos ∧ s.2.2.pos < r+1+m ∧ σ.spot t (at_ (r+a)) < σ.spot t (at_ (r+a) + 1) := by
    intro a ha
    obtain ⟨v,h⟩ := mid a ha
    obtain ⟨x,hx,u,w,ex⟩ := W.item h
    have D := Scene.during (a := at_ (r+a)) A₀ A₁ (W.mono (show p < r+a by omega) (by omega)).le (W.mono (show r+a < q by omega) q_lt).le
    rw [pos_,pos_] at D
    obtain ⟨e,⟨rc,τ,Q,-,hfp,us⟩,wr,-⟩ := did_writes hx ex
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (show (y a ((n+j)%depth)).dCells t.1 ≠ [] from fun h => by have := Slice.nonempty (y a ((n+j)%depth)) t.1; rw [h] at this; cases this)
    have hl' : H.X.In e l := by unfold Exec.In; rw [Q.bytes,hfp]; exact hl
    have data : Data l := by obtain ⟨_,-,-,_,-,-,rfl⟩ := (Slice.mem_dCells _).mp hl; exact trivial
    obtain ⟨⟨i',n',c'⟩,x',u',A,hu,name,rfl⟩ := σ.names Q hl' data
    have U : σ.Uses e l t i' n' c' u' := ⟨hu,⟨_,_,_,_,A,Q,name⟩,hl'⟩
    have hal : u'.alloc = false := by have := name.1; rw [us] at this; simpa using this.symm
    have hw : u'.write = true := name.2.2.2.1 (Q.writes.mp wr)
    obtain ⟨B,pc,hc⟩ := U.piece hσ hal
    have busy : ¬Idle x' := fun idle => by
      have r := (σ.item A.tag).symm.trans Q.here
      exact idle.2 _ (by rw [Option.some.inj r]; exact Q.mem) _ (by rw [hfp]; exact hl) data.seen
    obtain ⟨en,g₀,g₁⟩ := D _ A.cue ⟨_,A.tag,busy⟩
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ pc.mem) _ hc) _ hu
    simp only [hw,hal,Bool.not_true,Bool.or_false,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at this
    dsimp only at en g₀ g₁
    exact ⟨_,A.cue,en,by dsimp only; omega,by dsimp only; omega,((σ.placed t).moves A.tag A.cue fun loose => by have := loose.2 _ hu; rw [hw] at this; cases this).resolve_left busy⟩
  have : Inhabited Line := ⟨(0,0,{pos := 0})⟩
  choose! s h1 h2 h3 h4 h5 using each
  have up : ∀ a b, a < b → b < m → (s a).2.2.pos < (s b).2.2.pos := fun a b lt hb => by
    have B := σ.index (h1 a (lt.trans hb)) (h1 b hb) ((h5 a (lt.trans hb)).trans_le ((σ.placed t).mono (W.mono (show r+a < r+b by omega) (by omega))))
    unfold Before at B
    rw [h2 a (lt.trans hb),h2 b hb] at B
    omega
  have lo : ∀ a < m, r+1+a ≤ (s a).2.2.pos := fun a => by
    induction a with
    | zero => exact fun h => h3 0 h
    | succ a ih => intro h; have := up a (a+1) (by omega) h; have := ih (by omega); omega
  have hi : ∀ b < m, (s (m-1-b)).2.2.pos + b < r+1+m := fun b => by
    induction b with
    | zero => exact fun h => h4 _ (by omega)
    | succ b ih => intro h; have := up (m-1-(b+1)) (m-1-b) (by omega) (by omega); have := ih (by omega); omega
  intro a ha s' hs' _
  obtain rfl := Option.some.inj ((h1 a ha).symm.trans hs')
  have := lo a ha
  have := hi (m-1-a) (by omega)
  rw [show m-1-(m-1-a) = a by omega] at this
  exact ⟨h2 a ha,by omega,by omega⟩

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.walked
#print axioms Lachesis.GatedDelta.Scene.Walked.pins
