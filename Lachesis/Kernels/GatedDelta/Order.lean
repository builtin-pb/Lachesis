import Kernels.GatedDelta.Script
import Kernels.GatedDelta.JournalOfWord
import Proofs.Kit.Matrix.Handoff

/-! # From places in a script to causality

An access of a buffer stands at a cue of its thread's script. If a later
arrival of the thread covers it, and the reader of another thread stands
behind a wait for that arrival's phase, the first comes before the
second. The two conditions are read off the scripts. -/

namespace Lachesis.GatedDelta
open Front Exec Protocol

variable {k : KLaunch} {d : KDecoded} {H : History k d}

/-- Event `e` is of thread `t`'s record `i`: its own, or a unit's that it starts. -/
def Of (H : History k d) (e : H.E) (t : Thread k) (i : Nat) : Prop :=
  (∃ p y, H.X.ev e = .own t (t,i) p y) ∨ ∃ s b y, H.X.ev e = .unit s b ∧ H.X.ev s = .own t (t,i) 0 y

/-- The place of an access in its record, and its touch there. -/
def Stands (H : History k d) (e : H.E) (t : Thread k) (i : Nat) (r : Rec) (τ : Touch) : Prop :=
  (∃ p j a, name H e = .own t i p j ∧ (r.own[p]?).bind (·[j]?) = some (.acc a) ∧ τ = ⟨none,a.fp,none,a.op.writes,GatedDelta.usual a.op⟩) ∨
    ∃ u j a, name H e = .unit t i u j ∧ (r.unit[u]?).bind (·[j]?) = some a ∧ τ = ⟨some (r.starts u),a.fp,a.op.operand?,a.op.writes,GatedDelta.usual a.op⟩

/-- An access and its touch of the record. -/
structure Touches (H : History k d) (e : H.E) (t : Thread k) (i : Nat) (r : Rec) (τ : Touch) : Prop where
  here : (H.runs t)[i]? = some r
  mem : τ ∈ r.touches
  stands : Stands H e t i r τ
  bytes : H.X.fp e = τ.fp
  writes : H.X.Writes e ↔ τ.write = true
  operand : H.X.operand? e = τ.operand
  usual : τ.usual = true → ∃ op ∈ H.X.acc? e, GatedDelta.usual op.2 = true
  own : τ.how = none → ∃ p a, H.X.ev e = .own t (t,i) p (.acc a)
  unit : ∀ {op}, τ.how = some op → op ≠ .elem → ∃ s b, H.X.ev e = .unit s b ∧ H.X.ev s = .own t (t,i) 0 (.issue op)

private theorem plain_map {R R' : Type} {p : Perf} (f : R → R') (op : _root_.Lachesis.Op R p) : GatedDelta.usual (op.mapR f) = GatedDelta.usual op := by
  cases op with
  | read s u => cases s <;> cases u <;> rfl
  | write s => cases s <;> rfl
  | _ => rfl

private theorem mapR_kind {R R' : Type} (f : R → R') (op : _root_.Lachesis.Op R .unit) :
    (op.mapR f).writes = op.writes ∧ (op.mapR f).operand? = op.operand? := by
  cases op with
  | read s u v => cases u <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem touch {e : H.E} (hi : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) : ∃ t i r τ, Touches H e t i r τ := by
  have hn := Protocol.names H
  generalize hname : Protocol.name H = name at hn
  cases he : H.X.ev e with
  | init l v => exact (hi ⟨_,_,he⟩).elim
  | own t q p y =>
    obtain ⟨i,j,rfl,hnm,hy⟩ := Prog.own_name hn he
    cases y with
    | acc a =>
      have stand := hy
      obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨st,hst,h⟩ := Option.bind_eq_some_iff.mp h
      refine ⟨t,i,r,⟨none,a.fp,none,a.op.writes,GatedDelta.usual a.op⟩,hr,?_,.inl ⟨p,j,a,by rw [hname]; exact hnm,by simpa [ownAt,hr] using stand,rfl⟩,?_,?_,?_,fun h => ⟨_,by simp only [Exec.acc?,he]; rfl,(plain_map _ _).trans h⟩,fun _ => ⟨_,_,he⟩,nofun⟩
      · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hst,List.mem_of_getElem? h⟩,rfl⟩)
      · simp [Exec.fp,he,Ev.fp]
      · simp [Exec.Writes,Exec.acc?,he]
      · obtain ⟨fp,op⟩ := a
        cases op <;> simp [Exec.operand?,Exec.acc?,he,Op.operand?]
    | _ => simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,he] at hm
  | unit s b =>
    obtain ⟨t,i,u,j,r,b0,hnm,hr,hb,hs,eq⟩ := Prog.unit_name hn he
    obtain ⟨y,hy,hes⟩ : ∃ y, ownAt H.runs t i 0 u = some y ∧ H.X.ev s = .own t (t,i) 0 y := by
      have h := hn s
      rw [hs] at h
      cases hv : H.X.ev s <;> simp [Prog.evAt,hv,Event.mapE] at h
      obtain ⟨h1,rfl,rfl,rfl,rfl⟩ := h
      exact ⟨_,h1,rfl⟩
    obtain ⟨us,hus,hj⟩ := Option.bind_eq_some_iff.mp hb
    simp only [Access.mk.injEq] at eq
    have start : (r.own[0]?).bind (·[u]?) = some y := by simpa [ownAt,hr] using hy
    have ops : b.op.writes = b0.op.writes ∧ b.op.operand? = b0.op.operand? := by
      have h := mapR_kind name b.op
      rw [eq.2] at h
      exact ⟨h.1.symm.trans (mapR_kind _ b0.op).1,h.2.symm.trans (mapR_kind _ b0.op).2⟩
    refine ⟨t,i,r,⟨some (Rec.starts r u),b0.fp,b0.op.operand?,b0.op.writes,GatedDelta.usual b0.op⟩,hr,?_,.inr ⟨u,j,b0,by rw [hname]; exact hnm,hb,rfl⟩,?_,?_,?_,fun h => ⟨_,by simp only [Exec.acc?,he]; rfl,((plain_map name b.op).symm.trans ((congrArg _ eq.2).trans (plain_map _ _))).trans h⟩,nofun,?_⟩
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(us,u),mem_zipIdx_of_getElem? hus,?_⟩)
      exact List.mem_map.mpr ⟨b0,List.mem_of_getElem? hj,rfl⟩
    · rw [← eq.1]; simp [Exec.fp,he]
    · simp [Exec.Writes,Exec.acc?,he,ops.1]
    · simp [Exec.operand?,Exec.acc?,he,ops.2]
    · intro op hop ne
      refine ⟨s,b,he,?_⟩
      rw [hes]
      simp only [Option.some.injEq] at hop
      unfold Rec.starts at hop
      rw [start] at hop
      cases y <;> simp at hop <;> first | exact (ne hop.symm).elim | rw [hop]

theorem Touch.Apart.symm {τ τ' : Touch} (h : τ.Apart τ') : τ'.Apart τ := fun l d m m' => by
  rcases h l d m' m with ⟨a,b⟩ | a | a
  · exact .inl ⟨b,a⟩
  · exact .inr (.inr a)
  · exact .inr (.inl a)

private theorem spread {α : Type} {R : α → α → Prop} (sym : ∀ {a b}, R a b → R b a) {xs : List α} (h : xs.Pairwise R) {i j : Nat} {a b : α}
    (ha : xs[i]? = some a) (hb : xs[j]? = some b) (ne : i ≠ j) : R a b := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact List.pairwise_iff_getElem.mp h _ _ hi hj lt
  · exact sym (List.pairwise_iff_getElem.mp h _ _ hj hi lt)

/-- **Two accesses of one record** that share a byte of the buffers only read it, or one reads the operand to add to. -/
theorem apart {e x : H.E} {t : Thread k} {i : Nat} {r : Rec} {τ τ' : Touch} (T : Touches H e t i r τ) (T' : Touches H x t i r τ') (ne : e ≠ x)
    (h : r.touches.Pairwise Touch.Apart) (one : r.unit.length ≤ 1) : τ.Apart τ' := by
  unfold Rec.touches at h
  obtain ⟨own,unit,cross⟩ := List.pairwise_append.mp h
  have mine {p j : Nat} {a : Access Loc Empty .thread} (h : (r.own[p]?).bind (·[j]?) = some (.acc a)) :
      (⟨none,a.fp,none,a.op.writes,GatedDelta.usual a.op⟩ : Touch) ∈ r.own.flatten.filterMap fun | .acc a => some ⟨none,a.fp,none,a.op.writes,GatedDelta.usual a.op⟩ | _ => none := by
    obtain ⟨st,hst,h⟩ := Option.bind_eq_some_iff.mp h
    exact List.mem_filterMap.mpr ⟨_,List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hst,List.mem_of_getElem? h⟩,rfl⟩
  have theirs {u j : Nat} {a : Access Loc Nat .unit} (h : (r.unit[u]?).bind (·[j]?) = some a) :
      (⟨some (r.starts u),a.fp,a.op.operand?,a.op.writes,GatedDelta.usual a.op⟩ : Touch) ∈ r.unit.zipIdx.flatMap fun (b,u) => b.map fun a => ⟨some (r.starts u),a.fp,a.op.operand?,a.op.writes,GatedDelta.usual a.op⟩ := by
    obtain ⟨st,hst,h⟩ := Option.bind_eq_some_iff.mp h
    exact List.mem_flatMap.mpr ⟨(st,u),mem_zipIdx_of_getElem? hst,List.mem_map.mpr ⟨a,List.mem_of_getElem? h,rfl⟩⟩
  rcases T.stands with ⟨p,j,a,hn,ha,rfl⟩ | ⟨u,j,a,hn,ha,rfl⟩ <;> rcases T'.stands with ⟨p',j',a',hn',ha',rfl⟩ | ⟨u',j',a',hn',ha',rfl⟩
  · rw [List.pairwise_filterMap,List.pairwise_flatten] at own
    obtain ⟨st,hst,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨st',hst',ha'⟩ := Option.bind_eq_some_iff.mp ha'
    by_cases hp : p = p'
    · subst hp
      obtain rfl := Option.some.inj (hst.symm.trans hst')
      refine spread (fun h b hb b' hb' => (h b' hb' b hb).symm) (own.1 _ (List.mem_of_getElem? hst)) ha ha' (fun h => ne ?_) _ rfl _ rfl
      subst h; exact name_inj H (hn.trans hn'.symm)
    · exact spread (R := fun x y => ∀ a ∈ x, ∀ b ∈ y, _) (fun h a ha b hb c hc c' hc' => (h b hb a ha c' hc' c hc).symm) own.2 hst hst' hp _ (List.mem_of_getElem? ha) _ (List.mem_of_getElem? ha') _ rfl _ rfl
  · exact cross _ (mine ha) _ (theirs ha')
  · exact (cross _ (mine ha') _ (theirs ha)).symm
  · obtain ⟨st,hst,hj⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨st',hst',hj'⟩ := Option.bind_eq_some_iff.mp ha'
    obtain rfl : u = 0 := by have := (List.getElem?_eq_some_iff.mp hst).1; omega
    obtain rfl : u' = 0 := by have := (List.getElem?_eq_some_iff.mp hst').1; omega
    obtain rfl := Option.some.inj (hst.symm.trans hst')
    have := (List.pairwise_flatMap.mp unit).1 (st,0) (mem_zipIdx_of_getElem? hst)
    rw [List.pairwise_map] at this
    refine spread (R := fun a b : Access Loc Nat .unit => Touch.Apart _ _) (fun h => h.symm) (xs := st) this hj hj' (fun h => ne ?_)
    subst h; exact name_inj H (hn.trans hn'.symm)

/-- An execution whose threads follow their scripts, with the journals of its blocks. -/
structure Scene (H : History k d) where
  tags : Thread k → List (Option Tree.Item)
  lines : Thread k → List Line
  spot : Thread k → Nat → Nat
  /-- In the order of the chunks, and within a chunk in the cues' order. -/
  sorted : ∀ t, (lines t).Pairwise fun s s' => s.2.1 < s'.2.1 ∨ s.2.1 = s'.2.1 ∧ s.2.2.pos < s'.2.2.pos
  size : ∀ t, (tags t).length = (H.runs t).length
  item : ∀ {t} {i : Nat} {x : Tree.Item}, (tags t)[i]? = some (some x) → (H.runs t)[i]? = some x.recd
  still : ∀ {t} {i : Nat}, (tags t)[i]? = some none → (H.runs t)[i]? = some ⟨[],[]⟩
  here : ∀ {t} {i p j : Nat} {z}, ownAt H.runs t i p j = some z → ∃ e, H.X.ev e = .own t (t,i) p z
  placed : ∀ t, Tree.Placed t (lines t) (tags t) (spot t)
  J : ∀ c, Journal H c
  xs : ∀ c t, (J c).xs t = tags t
  sound : ∀ c, (J c).Sound
  ticks : ∀ t, (lines t).filterMap (Line.tick t) = trace k t.1 (wp t) (ln t) ((J t.1).elect t)

namespace Scene
variable (σ : Scene H) {t t' : Thread k} {i i' r : Nat} {e a b : H.E} {s : Line} {x : Tree.Item}

/-- The thread's action at record `i` is the script's cue `r`. -/
structure At (t : Thread k) (r i : Nat) (s : Line) (x : Tree.Item) : Prop where
  cue : (σ.lines t)[r]? = some s
  tag : (σ.tags t)[i]? = some (some x)
  spot : σ.spot t i = r
  fits : s.Fits t x

/-- A touch of a buffer, or of a barrier behind the first, is at a cue; and the cue names it, but for a barrier's own. -/
theorem seen {r : Rec} {τ : Touch} (h : Touches H e t i r τ) {l : Loc} (hl : H.X.In e l) (hd : Seen l) :
    ∃ s x, σ.At t (σ.spot t i) i s x ∧ x.recd = r ∧ (¬s.2.2.sync.sees l ∨ ∃ u ∈ s.2.2.uses, u.Names t s.2.1 τ) := by
  have lt : i < (σ.tags t).length := by rw [σ.size]; exact (List.getElem?_eq_some_iff.mp h.here).1
  have hl' : l ∈ τ.fp := h.bytes ▸ hl
  cases ht : (σ.tags t)[i] with
  | none =>
    have := σ.still ((List.getElem?_eq_getElem lt).trans (congrArg some ht))
    cases h.here.symm.trans this
    exact absurd h.mem (by simp [Rec.touches])
  | some x =>
    have tag := (List.getElem?_eq_getElem lt).trans (congrArg some ht)
    obtain rfl := Option.some.inj ((σ.item tag).symm.trans h.here)
    rcases (σ.placed t).fits tag with idle | ⟨s,hs,fit⟩
    · exact (idle.2 _ h.mem _ hl' hd).elim
    · exact ⟨s,x,⟨hs,tag,rfl,fit⟩,rfl,(fit.uses.named _ h.mem).imp (· _ hl') id⟩

/-- A touch of a buffer is one that a cue names. -/
theorem names {r : Rec} {τ : Touch} (h : Touches H e t i r τ) {l : Loc} (hl : H.X.In e l) (hd : Data l) :
    ∃ s x u, σ.At t (σ.spot t i) i s x ∧ u ∈ s.2.2.uses ∧ u.Names t s.2.1 τ ∧ x.recd = r := by
  obtain ⟨s,x,at_,hr,no | ⟨u,hu,name⟩⟩ := σ.seen h hl hd.seen
  · exact (no (Sync.sees_data hd)).elim
  · exact ⟨s,x,u,at_,hu,name,hr⟩

/-- A cue before one that the thread has reached has its action. -/
theorem reached (hs : (σ.lines t)[r]? = some s) (tight : ¬s.Loose) (hi : i ≤ (σ.tags t).length) (lt : r < σ.spot t i) :
    ∃ n x, n < i ∧ σ.At t r n s x := by
  obtain ⟨n,x,_,tag,at_,fit,_⟩ := (σ.placed t).full hs tight (lt.trans_le ((σ.placed t).mono hi))
  refine ⟨n,x,?_,hs,tag,at_,fit⟩
  by_contra ge
  exact absurd ((σ.placed t).mono (Nat.le_of_not_lt ge)) (by omega)

variable {σ}

theorem At.lt {r r' : Nat} {s s' : Line} {x x' : Tree.Item} (h : σ.At t r i s x) (h' : σ.At t r' i' s' x') (lt : r < r') : i < i' := by
  by_contra ge
  have := (σ.placed t).mono (Nat.le_of_not_lt ge)
  rw [h.spot,h'.spot] at this
  omega

theorem At.mark (h : σ.At t r i s x) {op : MbOp} (ht : s.tick t = some op) : (σ.J t.1).markAt t i op := by
  refine ⟨rfl,_,by rw [σ.xs]; exact h.tag,?_⟩
  exact h.fits.sync.1.trans ht

/-- The event of a cue that makes one. -/
theorem At.makes (h : σ.At t r i s x) {y : Ev Loc} (hy : x.recd.Makes y) : ∃ e p, H.X.ev e = .own t (t,i) p y := by
  obtain ⟨p,j,hy⟩ := hy
  obtain ⟨e,he⟩ := σ.here (t := t) (i := i) (p := p) (j := j) (z := y) (by rw [ownAt,σ.item h.tag]; exact hy)
  exact ⟨e,p,he⟩

/-- The issue of a unit's event, or the thread's event itself. -/
def Head (H : History k d) (e : H.E) (t : Thread k) (i : Nat) (s : H.E) : Prop :=
  (∃ p y, H.X.ev s = .own t (t,i) p y) ∧ (s = e ∨ H.X.IssueEdge s e)

/-- **Behind a wait.** What stands after a wait, and if it is Tensor Memory's behind an after-fence too, comes after
the wait's event. -/
theorem At.behind {r₀ r₁ : Nat} {s₀ : Line} {w : MbWord} {m : Nat} (h : σ.At t r i s x) (hs : (σ.lines t)[r₀]? = some s₀)
    (wait : s₀.tick t = some (.wait w m)) (lt : r₀ < r) {z : H.E} (hz : Head H e t i z)
    (cross : H.X.tcgen05 z = true → r₀ < r₁ ∧ r₁ < r ∧ ∃ s₁, (σ.lines t)[r₁]? = some s₁ ∧ s₁.2.2.sync = .fence .tcAfter) :
    ∃ q n, (σ.J t.1).happened (.wait w m) q ∧ H.X.BasePath q e ∧ (σ.J t.1).markAt t n (.wait w m) ∧ σ.spot t n = r₀ ∧
      name H q = .own t n 1 0 := by
  have hi : i ≤ (σ.tags t).length := (List.getElem?_eq_some_iff.mp h.tag).1.le
  have tight : ¬s₀.Loose := fun l => by simp [Line.tick,l.1,Sync.tick] at wait
  obtain ⟨n,x₀,lt₀,at₀⟩ := σ.reached hs tight hi (h.spot ▸ lt)
  have mark := at₀.mark wait
  obtain ⟨⟨p,y,ez⟩,tail⟩ := hz
  obtain ⟨q,hq,before,_⟩ := mark.record.prior ez lt₀
  obtain ⟨v,eq⟩ := mark.record.wait hq
  have po : H.X.po q z := H.po eq ez (.inl lt₀)
  have ordinary : H.X.tcgen05 q = false := by simp [Exec.tcgen05,eq]
  have path : H.X.BasePath q z := by
    cases tc : H.X.tcgen05 z with
    | false => exact (CausalPo.ordinary po ordinary tc).base
    | true =>
      obtain ⟨l₀,l₁,s₁,hs₁,sync⟩ := cross tc
      obtain ⟨n₁,x₁,lt₁,at₁⟩ := σ.reached hs₁ (fun l => by rw [Line.Loose,sync] at l; cases l.1) hi (h.spot ▸ l₁)
      have fit := at₁.fits.sync.2
      rw [sync] at fit
      obtain ⟨f,_,ef⟩ := at₁.makes fit
      exact Exec.path_after ef (H.po eq ef (.inl (at₀.lt at₁ l₀))) (H.po ef ez (.inl lt₁)) tc (not_allocator ordinary)
  refine ⟨q,n,⟨_,_,mark,hq⟩,?_,mark,at₀.spot,hq⟩
  rcases tail with rfl | edge
  · exact path
  · exact path.trans edge.base

/-- An arrival has one cue in the block. -/
theorem once {r r' : Nat} {s s' : Line} {w : MbWord} {m p : Nat} (hc : t.1 = t'.1) (hs : (σ.lines t)[r]? = some s) (hs' : (σ.lines t')[r']? = some s')
    (tick : s.tick t = some (.arrive w m p)) (tick' : s'.tick t' = some (.arrive w m p)) : t = t' ∧ r = r' := by
  obtain ⟨i,z,pos,op⟩ := locateTick (mark := Line.tick t) (by rw [σ.ticks]) hs tick
  obtain ⟨i',z',pos',op'⟩ := locateTick (mark := Line.tick t') (by rw [σ.ticks]) hs' tick'
  have hl (t : Thread k) : ln t < 32 := Nat.mod_lt _ (by decide)
  let P : Place k t.1 := ⟨wp t,ln t,_,i,z,hl t,pos.listed⟩
  have lead : (σ.J t'.1).elect t' = (σ.J t.1).elect t' := by
    have : ∀ c, t.1 = c → (σ.J c).elect t' = (σ.J t.1).elect t' := by rintro _ rfl; rfl
    exact this _ hc
  let P' : Place k t.1 := ⟨wp t',ln t',(σ.J t.1).elect t',i',z',hl t',by rw [← lead,hc]; exact pos'.listed⟩
  have same : P = P' := sameArrival (lead := (σ.J t.1).lead) (x := w) (m := m) (p := p) op ⟨H.setup.wp_lt t,rfl⟩ (by rw [← op',← hc]; rfl) ⟨H.setup.wp_lt t',rfl⟩
  have e1 : wp t = wp t' := congrArg Place.w same
  have e2 : ln t = ln t' := congrArg Place.lane same
  obtain rfl : t = t' := by
    refine Prod.ext hc (Fin.ext ?_)
    unfold wp at e1; unfold ln at e2; omega
  have e3 : i = i' := congrArg Place.i same
  have e4 : z = z' := congrArg Place.tick same
  subst e3 e4
  exact ⟨rfl,pos.one pos' (hl t)⟩

/-- **Heard.** Behind a wait stands every arrival of the earlier phases, each at its cue. -/
theorem heard {r₁ : Nat} {s₁ : Line} {w : MbWord} {m m' p : Nat} {q : H.E} (hc : t.1 = t'.1) (hs : (σ.lines t)[r₁]? = some s₁)
    (tick : s₁.tick t = some (.arrive w m p)) (hq : (σ.J t.1).happened (.wait w m') q) (lt : m < m') (hp : p < w.mode.slots) :
    ∃ a n x, σ.At t r₁ n s₁ x ∧ name H a = position t n (.arrive w m p) ∧ (σ.J t.1).markAt t n (.arrive w m p) ∧ H.X.BasePath a q := by
  obtain ⟨a,⟨u,n,mark,hn⟩,_,obs,sync⟩ := (σ.sound t.1).heard hq m lt p hp
  obtain ⟨hu,y,hy,my⟩ := id mark
  rw [σ.xs] at hy
  cases y with
  | none => cases my
  | some x =>
    rcases (σ.placed u).fits hy with idle | ⟨s,hs',fit⟩
    · exact absurd (idle.1.symm.trans my) nofun
    · obtain ⟨rfl,rfl⟩ := σ.once hu.symm hs hs' tick (fit.sync.1.symm.trans my)
      obtain rfl := Option.some.inj (hs.symm.trans hs')
      exact ⟨a,n,x,⟨hs,hy,rfl,fit⟩,hn,mark,obs.path H.ok sync⟩

/-! ## Out of a thread -/

/-- How an access by the cue `r` is over at the arrival `r₁` of its thread, which the operation `via` makes. The first
argument is the operation that makes the access. -/
inductive Exits (S : List Line) (r r₁ : Nat) : Option AsyncOp → Option AsyncOp → Prop
  | own (lt : r < r₁) : Exits S r r₁ none none
  | lane {rw rf : Nat} {s s' : Line} {b : Bool} (hw : S[rw]? = some s) (wait : s.2.2.sync = .join (.tc b)) (hf : S[rf]? = some s')
      (fence : s'.2.2.sync = .fence .tcBefore) (h₁ : r < rw) (h₂ : rw < rf) (h₃ : rf < r₁) : Exits S r r₁ (some (if b then .tcSt else .tcLd)) none
  | product {op : AsyncOp} (lt : r < r₁) (hop : op.committed = true) : Exits S r r₁ (some op) (some .commit)
  | copy (eq : r = r₁) : Exits S r r₁ (some .bulkMb) (some .bulkMb)
  | feed (lt : r < r₁) : Exits S r r₁ (some .cpAsync) (some .cpArrive)
  | send {rg rw : Nat} {s s' : Line} (hg : S[rg]? = some s) (group : s.2.2.sync = .group) (hw : S[rw]? = some s') (wait : s'.2.2.sync = .join (.group true 0))
      (h₁ : r < rg) (h₂ : rg < rw) (h₃ : rw < r₁) : Exits S r r₁ (some .bulkGroup) none

/-- An arrival's event, by the operation that makes it. -/
theorem At.tells {w : MbWord} {m p : Nat} {x' : Channel} {bk : Bool} {j u : Nat} {seat : Seat} {via : Option AsyncOp} (h : σ.At t r i s x)
    (sync : s.2.2.sync = .tell x' bk j u seat via) (mark : (σ.J t.1).markAt t i (.arrive w m p)) (hn : name H a = position t i (.arrive w m p)) :
    (via = none ∧ ∃ ac, H.X.ev a = .own t (t,i) 0 (.acc ac) ∧ ∃ fp v, ac = ⟨fp, .rmw (.strong (.relaxed,.release) .cta) (w.mode.upd p) (some .ret) v⟩) ∨
      ∃ op b v fp, via = some op ∧ H.X.ev a = .unit b (.signal fp (w.mode.upd p) v) ∧ H.X.ev b = .own t (t,i) 0 (.issue op) ∧
        ∀ {op' e'}, H.X.ev e' = .own t (t,i) 0 (.issue op') → e' = b := by
  have fit := h.fits.sync.2
  rw [sync] at fit
  have here := σ.item h.tag
  obtain ⟨r₀,hr₀,v,hv⟩ := mark.record
  obtain rfl := Option.some.inj (here.symm.trans hr₀)
  cases hs : signal (wp t) w p with
  | none =>
    obtain ⟨v,ev⟩ := mark.record.direct hs hn
    cases via with
    | none => exact .inl ⟨rfl,_,ev,_,_,rfl⟩
    | some op => rw [hs] at hv; cases hv.symm.trans fit
  | some n =>
    cases via with
    | none =>
      have fit : x.recd.unit = [] := fit
      rw [hs] at hv
      simp [fit] at hv
    | some op =>
      obtain ⟨b,v,hv,hb⟩ := mark.record.unit hs hn
      have fit : x.recd.own[0]? = some [.issue op] := fit
      refine .inr ⟨op,b,v,_,rfl,hv,own_at hb (by simp [ownAt,here,fit]),fun {op' e'} he => ?_⟩
      obtain ⟨_,l,hp,hn',hh⟩ := Prog.own_name (Protocol.names H) he
      simp only [Prod.mk.injEq,true_and] at hp
      subst hp
      have zero : l = 0 := by
        cases l
        · rfl
        · simp [ownAt,here,fit] at hh
      subst zero
      exact name_inj H (hn'.trans hb.symm)

private theorem upd_mb (w : MbWord) (p : Nat) : ∃ a b, w.mode.upd p = .mb a b := by
  unfold MbWord.mode Exec.Ring.Mode.upd
  obtain ⟨x,b,n⟩ := w
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> exact ⟨_,_,rfl⟩

theorem plain_arrive {q : Thread k × Nat} {fp : List Loc} {w : MbWord} {p : Nat} {v : Val}
    (ha : H.X.ev a = .own t q 0 (.acc ⟨fp, .rmw (.strong (.relaxed,.release) .cta) (w.mode.upd p) (some .ret) v⟩)) : H.X.tcgen05 a = false := by
  obtain ⟨_,_,e⟩ := upd_mb w p
  rw [e] at ha
  simp [Exec.tcgen05,ha]

/-- A thread arrives once at a seat of a phase. -/
theorem mark_one {w : MbWord} {m p i n : Nat} (h : (σ.J t.1).markAt t i (.arrive w m p)) (h' : (σ.J t.1).markAt t n (.arrive w m p)) : i = n := by
  obtain ⟨-,y,hy,my⟩ := h
  obtain ⟨-,y',hy',my'⟩ := h'
  have front := (σ.J t.1).front (t := t) rfl
  obtain ⟨i₁,z,pos,op⟩ := locateTick front hy my
  obtain ⟨i₂,z',pos',op'⟩ := locateTick front hy' my'
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  let P : Place k t.1 := ⟨wp t,ln t,_,i₁,z,hl,pos.listed⟩
  let P' : Place k t.1 := ⟨wp t,ln t,_,i₂,z',hl,pos'.listed⟩
  have same : P = P' := sameArrival (lead := (σ.J t.1).lead) (x := w) (m := m) (p := p) op ⟨H.setup.wp_lt t,rfl⟩ op' ⟨H.setup.wp_lt t,rfl⟩
  have e3 : i₁ = i₂ := congrArg Place.i same
  have e4 : z = z' := congrArg Place.tick same
  subst e3 e4
  exact pos.one pos' hl

/-- **An access is over at an arrival.** -/
theorem At.leaves {w : MbWord} {m p : Nat} {x' : Channel} {bk : Bool} {j u n : Nat} {seat : Seat} {via : Option AsyncOp} {τ : Touch} {r₁ : Nat} {s₁ : Line} {x₁ : Tree.Item}
    (h : σ.At t r i s x) (T : Touches H e t i x.recd τ) (ord : H.X.obj e = false) (h₁ : σ.At t r₁ n s₁ x₁)
    (sync : s₁.2.2.sync = .tell x' bk j u seat via) (mark : (σ.J t.1).markAt t n (.arrive w m p)) (hn : name H a = position t n (.arrive w m p))
    (out : Exits (σ.lines t) r r₁ τ.how via) :
    H.X.BaseCause e a ∧ ((τ.how = some .bulkMb ∨ τ.how = some .bulkGroup) → ∃ f, H.X.CompletedBy e f ∧ (∀ t r k n, H.X.ev f ≠ .own t r k (.asyncWait (.groupRead n))) ∧
      (f = a ∨ H.X.BasePath f a)) := by
  have len : n ≤ (σ.tags t).length := (List.getElem?_eq_some_iff.mp h₁.tag).1.le
  have issued {op} (hh : τ.how = some op) (ne : op ≠ .elem) : ∃ i₀, H.X.Issued e i₀ op ∧ H.X.ev i₀ = .own t (t,i) 0 (.issue op) := by
    obtain ⟨s₀,b,he,hs⟩ := T.unit hh ne
    exact ⟨s₀,⟨by simp [issueOf,he],by simp [asyncOp,hs]⟩,hs⟩
  have fact := h₁.tells sync mark hn
  generalize hh : τ.how = how at out
  cases out with
  | own lt =>
    obtain ⟨_,_,he⟩ := T.own hh
    rcases fact with ⟨-,_,ha,-⟩ | ⟨_,_,_,_,no,-⟩
    · exact ⟨.of_po_acc (H.po he ha (.inl (h.lt h₁ lt))) he ha,by simp⟩
    · cases no
  | @lane rw_ rf sw sf b hw wait hf fence h₁' h₂ h₃ =>
    obtain ⟨i₀,iss,hi⟩ := issued hh (by cases b <;> decide)
    rcases fact with ⟨-,_,ha,_,_,rfl⟩ | ⟨_,_,_,_,no,-⟩
    · obtain ⟨nf,xf,lf,Af⟩ := σ.reached hf (fun l => by rw [Line.Loose,fence] at l; cases l.1) len (h₁.spot ▸ h₃)
      obtain ⟨nw,xw,lw,Aw⟩ := σ.reached hw (fun l => by rw [Line.Loose,wait] at l; cases l.1) len (h₁.spot ▸ h₂.trans h₃)
      have ff := Af.fits.sync.2
      rw [fence] at ff
      obtain ⟨f,_,ef⟩ := Af.makes ff
      have fw := Aw.fits.sync.2
      rw [wait] at fw
      obtain ⟨q,_,eq⟩ := Aw.makes fw
      obtain ⟨c,hc,path⟩ := Issued.wait_before (w := b) iss ord eq ef (H.po hi eq (.inl (h.lt Aw h₁'))) (H.po eq ef (.inl (Aw.lt Af h₂)))
      exact ⟨hc.reach.path (path.trans (path_plain (H.po ef ha (.inl lf)) (.inr ⟨_,_,_,ef⟩) (plain_arrive ha))),by cases b <;> simp⟩
    · cases no
  | product lt hop =>
    obtain ⟨i₀,iss,hi⟩ := issued hh (by rintro rfl; cases hop)
    rcases fact with ⟨no,-⟩ | ⟨_,b,_,_,eq,ha,hb,-⟩
    · cases no
    · cases eq
      exact ⟨(Issued.reported iss ord hop (H.po hi hb (.inl (h.lt h₁ lt))) (by simp [asyncOp,hb]) (by simp [issueOf,ha])).reach,by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> cases hop⟩
  | copy eq =>
    obtain ⟨i₀,iss,hi⟩ := issued hh (by decide)
    rcases fact with ⟨no,-⟩ | ⟨_,b,_,_,-,ha,hb,one⟩
    · cases no
    · subst eq
      obtain ⟨-,y,hy,my⟩ := id mark
      rw [σ.xs] at hy
      obtain rfl := Option.some.inj (hy.symm.trans h₁.tag)
      have cues := Option.some.inj (h.cue.symm.trans h₁.cue)
      subst cues
      obtain rfl := mark_one (h.mark (h₁.fits.sync.1.symm.trans my)) mark
      obtain rfl := one hi
      have done : H.X.CompletedBy e a := ⟨ord,.inl ⟨⟨_,iss.1,by simp [issueOf,ha]⟩,by
        obtain ⟨_,_,e⟩ := upd_mb w p
        rw [e] at ha
        simp [Exec.obj,acc?,ha,Access.signal,Op.obj,Upd.obj]⟩⟩
      exact ⟨done.reach,fun _ => ⟨_,done,by simp [ha],.inl rfl⟩⟩
  | feed lt =>
    obtain ⟨i₀,iss,hi⟩ := issued hh (by decide)
    rcases fact with ⟨no,-⟩ | ⟨_,b,_,_,eq,ha,hb,-⟩
    · cases no
    · cases eq
      have done : H.X.CompletedBy e a := ⟨ord,.inr ⟨_,_,iss,by simp [TrackedByArm,ha,asyncOp,hb,H.po hi hb (.inl (h.lt h₁ lt))]⟩⟩
      exact ⟨done.reach,by simp⟩
  | @send rg rw_ sg sw hg group hw wait h₁' h₂ h₃ =>
    obtain ⟨i₀,iss,hi⟩ := issued hh (by decide)
    rcases fact with ⟨-,_,ha,_,_,rfl⟩ | ⟨_,_,_,_,no,-⟩
    · obtain ⟨ng,xg,lg,Ag⟩ := σ.reached hg (fun l => by rw [Line.Loose,group] at l; cases l.1) len (h₁.spot ▸ h₂.trans h₃)
      obtain ⟨nw,xw,lw,Aw⟩ := σ.reached hw (fun l => by rw [Line.Loose,wait] at l; cases l.1) len (h₁.spot ▸ h₃)
      have fg := Ag.fits.sync.2
      rw [group] at fg
      obtain ⟨g,_,eg⟩ := Ag.makes fg
      have fw := Aw.fits.sync.2
      rw [wait] at fw
      obtain ⟨q,_,eq⟩ := Aw.makes fw
      have done : H.X.CompletedBy e q := ⟨ord,.inr ⟨_,_,iss,by
        simp only [TrackedByArm,eq]
        exact ⟨by simp,g,H.po hi eg (.inl (h.lt Ag h₁')),by simp [IsCommitGroup,eg],H.po eg eq (.inl (Ag.lt Aw h₂))⟩⟩⟩
      have path := (CausalPo.ordinary (H.po eq ha (.inl lw)) (by simp [Exec.tcgen05,eq]) (plain_arrive ha)).base
      exact ⟨done.reach.path path,fun _ => ⟨_,done,by simp [eq],.inr path⟩⟩
    · cases no

/-! ## Into another thread -/

/-- How two accesses' proxies meet. A tensor core operation and a bulk copy reach shared memory by the asynchronous proxy. -/
def slow : Option AsyncOp → Bool
  | some op => op.asyncProxy
  | none => false

inductive Crosses (S S' : List Line) (r r₁ r₀ r' : Nat) (how how' : Option AsyncOp) : Prop
  | same (eq : slow how = slow how') : Crosses S S' r r₁ r₀ r' how how'
  | before {rf : Nat} {s : Line} (own : how = none) (hf : S[rf]? = some s) (fence : s.2.2.sync = .fence (.proxy (.sp .shared))) (h₁ : r < rf) (h₂ : rf < r₁)
      (far : slow how' = true) : Crosses S S' r r₁ r₀ r' how how'
  | after {rf : Nat} {s : Line} (own : how' = none) (hf : S'[rf]? = some s) (fence : s.2.2.sync = .fence (.proxy (.sp .shared))) (h₁ : r₀ < rf) (h₂ : rf < r') :
      Crosses S S' r r₁ r₀ r' how how'
  | done (bulk : how = some .bulkMb ∨ how = some .bulkGroup) (far : slow how' = false) : Crosses S S' r r₁ r₀ r' how how'

/-- An ordinary access of the buffers. -/
structure Plain (H : History k d) (e : H.E) (t : Thread k) (i : Nat) (r : Rec) (τ : Touch) : Prop where
  touch : Touches H e t i r τ
  usual : τ.usual = true
  operand : ∀ a, τ.operand ≠ some (.map a)
  issue : τ.how ≠ some .elem

theorem Plain.obj {r : Rec} {τ : Touch} (P : Plain H e t i r τ) : H.X.obj e = false := by
  obtain ⟨op,hop,hp⟩ := P.touch.usual P.usual
  rw [Exec.obj,hop]
  obtain ⟨_,op⟩ := op
  cases op with
  | rmw s => cases hp
  | fresh => cases hp
  | nc => cases hp
  | read s u => cases s <;> cases u <;> first | rfl | cases hp
  | _ => rfl

theorem Plain.fast {r : Rec} {τ : Touch} (P : Plain H e t i r τ) (hs : slow τ.how = false) : H.X.proxy e = .generic := by
  cases hh : τ.how with
  | none =>
    obtain ⟨_,⟨fp,op⟩,he⟩ := P.touch.own hh
    obtain ⟨op',hop,hp⟩ := P.touch.usual P.usual
    simp only [Exec.acc?,he,Option.mem_def,Option.some.injEq] at hop
    subst hop
    simp only [Exec.proxy,he]
    cases op <;> first | rfl | cases hp
  | some op =>
    obtain ⟨b,a,he,hb⟩ := P.touch.unit hh (fun h => P.issue (h ▸ hh))
    have hop := P.operand
    rw [← P.touch.operand] at hop
    simp only [Exec.operand?,Exec.acc?,he,Option.bind_some] at hop
    rw [hh] at hs
    simp only [Exec.proxy,he]
    rw [ite_eq_right (by rcases h : a.op.operand? with _ | (_ | _ | _ | b) <;> simp_all),ite_eq_right (by simp [asyncOp,hb]; intro _ h; rw [show op.asyncProxy = false from hs] at h; cases h)]

/-- The access's bytes are of its own block's shared memory. -/
def Local (H : History k d) (t : Thread k) (e : H.E) : Prop := ∀ l, H.X.In e l → H.X.space l = .shared ∧ H.X.home l = t.1

theorem Plain.slow {r : Rec} {τ : Touch} (P : Plain H e t i r τ) (hs : slow τ.how = true) (own : Local H t e) {l : Loc} (hl : H.X.In e l) :
    H.X.proxy e = .async ∧ H.X.ctaOf e = t.1 := by
  cases hh : τ.how with
  | none => rw [hh] at hs; cases hs
  | some op =>
    obtain ⟨b,a,he,hb⟩ := P.touch.unit hh (fun h => P.issue (h ▸ hh))
    rw [hh] at hs
    have hop := P.operand
    rw [← P.touch.operand] at hop
    simp only [Exec.operand?,Exec.acc?,he,Option.bind_some] at hop
    have hp : H.X.proxy e = .async := proxy_async he (by have := P.obj; simpa [Exec.obj,acc?,he] using this) (by simp [asyncOp,hb]) hs
      (fun l hl => by rw [(own l (by simpa [Exec.In,Exec.fp,he] using hl)).1]; decide) hop
    exact ⟨hp,ctaOf_shared hp own (List.ne_nil_of_mem hl)⟩

/-- **Two threads' accesses are in causality order** if the first is over at an arrival that the second's thread has waited for. -/
theorem At.hand {τ τ' : Touch} {r' r₀ r₁ : Nat} {s' s₀ s₁ : Line} {x' : Tree.Item} {e' : H.E} {l : Loc} {w : MbWord} {m m' p : Nat}
    {y : Channel} {bk : Bool} {j u : Nat} {seat : Seat} {via : Option AsyncOp}
    (h : σ.At t r i s x) (P : Plain H e t i x.recd τ) (h' : σ.At t' r' i' s' x') (P' : Plain H e' t' i' x'.recd τ') (hc : t.1 = t'.1)
    (hs₁ : (σ.lines t)[r₁]? = some s₁) (sync : s₁.2.2.sync = .tell y bk j u seat via) (tick₁ : s₁.tick t = some (.arrive w m p)) (hp : p < w.mode.slots)
    (hs₀ : (σ.lines t')[r₀]? = some s₀) (tick₀ : s₀.tick t' = some (.wait w m')) (lt : m < m') (lt₀ : r₀ < r')
    (out : Exits (σ.lines t) r r₁ τ.how via)
    (into : ∀ op, τ'.how = some op → op.tcgen05 = true → ∃ (r₂ : Nat) (s₂ : Line), r₀ < r₂ ∧ r₂ < r' ∧ (σ.lines t')[r₂]? = some s₂ ∧ s₂.2.2.sync = .fence .tcAfter)
    (ne : e ≠ e') (hl : H.X.In e l) (hl' : H.X.In e' l)
    (kind : (H.X.space l = .tmem) ∨ (Local H t e ∧ Local H t' e' ∧ Crosses (σ.lines t) (σ.lines t') r r₁ r₀ r' τ.how τ'.how)) : H.X.Cause e e' := by
  have hv : (t.1 : Nat) = t'.1 := congrArg Fin.val hc
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by
    obtain ⟨_,_,_,_,_,hcta,_⟩ := H.graph
    rw [hcta]; rfl
  have turn : ∀ c, t.1 = c → ∀ q, (σ.J c).happened (.wait w m') q → (σ.J t.1).happened (.wait w m') q := by rintro _ rfl q h; exact h
  have calm {r : Rec} {τ : Touch} {e : H.E} {t : Thread k} {i : Nat} (P : Plain H e t i r τ) (hh : τ.how = none) : ∃ p a, H.X.ev e = .own t (t,i) p (.acc a) ∧ H.X.tcgen05 e = false := by
    obtain ⟨_,⟨fp,op⟩,he⟩ := P.touch.own hh
    obtain ⟨op',hop,hp⟩ := P.touch.usual P.usual
    simp only [Exec.acc?,he,Option.mem_def,Option.some.injEq] at hop
    subst hop
    refine ⟨_,_,he,?_⟩
    simp only [Exec.tcgen05,he]
    cases op <;> first | rfl | cases hp
  -- the arrival that a wait hears
  have arrives {q} (hq : (σ.J t'.1).happened (.wait w m') q) : ∃ a n x₁, σ.At t r₁ n s₁ x₁ ∧ H.X.BaseCause e a ∧ H.X.BasePath a q ∧
      (τ.how = none → via = none → ∃ v, H.X.ev a = .own t (t,n) 0 (.acc v) ∧ H.X.tcgen05 a = false) ∧
      ((τ.how = some .bulkMb ∨ τ.how = some .bulkGroup) → ∃ f, H.X.CompletedBy e f ∧ (∀ t r k n, H.X.ev f ≠ .own t r k (.asyncWait (.groupRead n))) ∧
        (f = a ∨ H.X.BasePath f a)) := by
    obtain ⟨a,n,x₁,A,hn,mark,path⟩ := σ.heard hc hs₁ tick₁ (turn _ hc _ hq) lt hp
    obtain ⟨c,more⟩ := h.leaves P.touch P.obj A sync mark hn out
    refine ⟨a,n,x₁,A,c,path,fun _ hv => ?_,more⟩
    subst hv
    rcases A.tells sync mark hn with ⟨-,_,ha,_,_,rfl⟩ | ⟨_,_,_,_,no,-⟩
    · exact ⟨_,ha,plain_arrive ha⟩
    · cases no
  -- the head of the second access
  obtain ⟨z,head,tc⟩ : ∃ z, Head H e' t' i' z ∧ (H.X.tcgen05 z = true → ∃ op, τ'.how = some op ∧ op.tcgen05 = true) := by
    cases hh : τ'.how with
    | none =>
      obtain ⟨p,a,he,ht⟩ := calm P' hh
      exact ⟨e',⟨⟨_,_,he⟩,.inl rfl⟩,fun h => by rw [ht] at h; cases h⟩
    | some op =>
      obtain ⟨b,a,he,hb⟩ := P'.touch.unit hh (fun h => P'.issue (h ▸ hh))
      exact ⟨b,⟨⟨_,_,hb⟩,.inr ⟨P'.obj,by simp [issueOf,he]⟩⟩,fun h => ⟨op,rfl,by simpa [Exec.tcgen05,hb] using h⟩⟩
  have whole : ∃ q, (σ.J t'.1).happened (.wait w m') q ∧ H.X.BasePath q e' := by
    cases htc : H.X.tcgen05 z with
    | false =>
      obtain ⟨q,_,hq,path,_⟩ := h'.behind (r₁ := 0) hs₀ tick₀ lt₀ head (fun h => by rw [htc] at h; cases h)
      exact ⟨q,hq,path⟩
    | true =>
      obtain ⟨op,ho,ht⟩ := tc htc
      obtain ⟨r₂,s₂,l₁,l₂,hs₂,fence⟩ := into op ho ht
      obtain ⟨q,_,hq,path,_⟩ := h'.behind hs₀ tick₀ lt₀ head (fun _ => ⟨l₁,l₂,s₂,hs₂,fence⟩)
      exact ⟨q,hq,path⟩
  obtain ⟨q,hq,path⟩ := whole
  obtain ⟨a,n,x₁,A,c,path',calm',more⟩ := arrives hq
  have all := c.path (path'.trans path)
  rcases kind with tensor | ⟨own,own',cross⟩
  · have nt {r : Rec} {τ : Touch} {e : H.E} {t : Thread k} {i : Nat} (P : Plain H e t i r τ) : H.X.proxy e ≠ .texture := by
      cases hs : slow τ.how with
      | false => rw [P.fast hs]; decide
      | true =>
        cases hh : τ.how with
        | none => rw [hh] at hs; cases hs
        | some op =>
          obtain ⟨b,a,he,hb⟩ := P.touch.unit hh (fun h => P.issue (h ▸ hh))
          simp only [Exec.proxy,he]
          split_ifs <;> decide
    exact all.on_cell hl hl' tensor ne (by rw [P.touch.operand]; exact P.operand) (by rw [P'.touch.operand]; exact P'.operand) (nt P) (nt P')
  · cases cross with
    | same eq =>
      cases hs : slow τ.how with
      | false => exact all.cause ne (P.fast hs) (P'.fast (eq ▸ hs))
      | true =>
        obtain ⟨p1,c1⟩ := P.slow hs own hl
        obtain ⟨p2,c2⟩ := P'.slow (eq ▸ hs) own' hl'
        exact .inl (all.one_proxy ne (p1.trans p2.symm) (.inr (c1.trans (hv.trans c2.symm))))
    | @before rf sf no hf fence h₁ h₂ far =>
      obtain ⟨_,_,he,ht⟩ := calm P no
      have hn : via = none := by
        generalize hh : τ.how = how at out
        rw [no] at hh; subst hh
        cases out; rfl
      obtain ⟨_,ha,hta⟩ := calm' no hn
      have len : n ≤ (σ.tags t).length := (List.getElem?_eq_some_iff.mp A.tag).1.le
      obtain ⟨nf,xf,lf,Af⟩ := σ.reached hf (fun l => by rw [Line.Loose,fence] at l; cases l.1) len (A.spot ▸ h₂)
      have ff := Af.fits.sync.2
      rw [fence] at ff
      obtain ⟨f,_,ef⟩ := Af.makes ff
      have fc : H.X.tcgen05 f = false := by simp [Exec.tcgen05,ef]
      obtain ⟨p2,c2⟩ := P'.slow far own' hl'
      have cf : H.X.ctaOf f = t.1 := by simp only [Exec.ctaOf,Exec.thOf,ef]; exact cta _
      exact .inl (ProxyPreserved.cross ne (CausalPo.ordinary (H.po he ef (.inl (h.lt Af h₁))) ht fc).base.reach (.inl (P.fast (by rw [no]; rfl)))
        (.inr (ProxyFence.shared ef p2 (c2.trans (hv.symm.trans cf.symm)) fun l hl => ⟨(own' l hl).1,(own' l hl).2.trans (hv.symm.trans cf.symm)⟩))
        ((CausalPo.ordinary (H.po ef ha (.inl lf)) fc hta).base.trans (path'.trans path)))
    | @after rf sf no hf fence h₁ h₂ =>
      obtain ⟨_,_,he,ht⟩ := calm P' no
      have len : i' ≤ (σ.tags t').length := (List.getElem?_eq_some_iff.mp h'.tag).1.le
      obtain ⟨nf,xf,lf,Af⟩ := σ.reached hf (fun l => by rw [Line.Loose,fence] at l; cases l.1) len (h'.spot ▸ h₂)
      have ff := Af.fits.sync.2
      rw [fence] at ff
      obtain ⟨f,_,ef⟩ := Af.makes ff
      have fc : H.X.tcgen05 f = false := by simp [Exec.tcgen05,ef]
      obtain ⟨q,_,hq,path,_⟩ := Af.behind (r₁ := 0) hs₀ tick₀ h₁ (z := f) ⟨⟨_,_,ef⟩,.inl rfl⟩ (fun h => by rw [fc] at h; cases h)
      obtain ⟨a,n,x₁,A,c,path',-,-⟩ := arrives hq
      have cf : H.X.ctaOf f = t'.1 := by simp only [Exec.ctaOf,Exec.thOf,ef]; exact cta _
      refine .inl (ProxyPreserved.cross ne (c.path (path'.trans path)) ?_ (.inl (P'.fast (by rw [no]; rfl))) (CausalPo.ordinary (H.po ef he (.inl lf)) fc ht).base)
      cases hs : slow τ.how with
      | false => exact .inl (P.fast hs)
      | true =>
        obtain ⟨p1,c1⟩ := P.slow hs own hl
        exact .inr (.inl (ProxyFence.shared ef p1 (c1.trans (hv.trans cf.symm)) fun l hl => ⟨(own l hl).1,(own l hl).2.trans (hv.trans cf.symm)⟩))
    | done bulk far =>
      obtain ⟨f,comp,nr,way⟩ := more bulk
      have pf : H.X.BasePath f e' := by
        rcases way with rfl | way
        · exact path'.trans path
        · exact way.trans (path'.trans path)
      refine .inl (ProxyPreserved.cross ne comp.reach (.inr (.inr (.inr ⟨?_,comp,.inr nr⟩))) (.inl (P'.fast far)) pf)
      rcases bulk with hh | hh
      · obtain ⟨b,_,he,hb⟩ := P.touch.unit hh (by decide)
        exact ⟨b,by simp [issueOf,he],by simp [asyncOp,hb,AsyncOp.bulk]⟩
      · obtain ⟨b,_,he,hb⟩ := P.touch.unit hh (by decide)
        exact ⟨b,by simp [issueOf,he],by simp [asyncOp,hb,AsyncOp.bulk]⟩

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.touch
#print axioms Lachesis.GatedDelta.apart
#print axioms Lachesis.GatedDelta.Scene.At.hand
