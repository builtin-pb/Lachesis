import Proofs.Exist.Serial
import Proofs.Kit.Lines

/-!
# Serial choices for a single line

Re-evaluate the actual instruction after changing the values supplied
to it. The scan follows the issue order across destinations, and within
a unit follows the tiers of the order used by the realization proof.
-/

namespace Lachesis.Exist.Single

variable {R L : Type} {d : L → Space} {M : Mem L} {fail : Nat}

/-- Replaying this line leaves the meeting counts unchanged. A cancellation
request gets the chosen failure response. -/
def Accepted [DecidableEq L] (d : L → Space) (M : Mem L) (fail : Nat) (s : TState R) : Option (StepOut L × TState R) → Prop
  | some (r,z) => Serial d M r ∧ z.meets = s.meets ∧ z.clu = s.clu ∧
      (∀ l o y, Ev.meet l o y ∉ r.own.flatten) ∧
      ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → n = fail
  | none => False

theorem okRead {p : Perf} {op : Op R p} {src : R → Val}
    {v : Val} {ls : List L} (hr : Mem.Read d M ls v)
    (rd : op.rv? = some v) (nb : op.blocks = false) :
    (effect src ⟨ls,op⟩).Ok d M := by
  constructor
  · intro y hy
    obtain rfl := Option.some.inj (rd.symm.trans hy)
    exact hr
  · exact fun h => by rw [nb] at h; cases h

theorem okWrite {p : Perf} {op : Op R p} {src : R → Val}
    {ls : List L} (rd : op.rv? = none) (nb : op.blocks = false) :
    (effect src ⟨ls,op⟩).Ok d M := by
  constructor
  · intro y hy
    cases rd.symm.trans hy
  · exact fun h => by rw [nb] at h; cases h

/-- Choose the values of a group of reads in one state. The auxiliary
payload may be, for example, the register value returned by a load. -/
theorem series {A B : Type} {xs : List A} {P : A → B → Prop} {Q : B → Prop}
    (h : ∀ x ∈ xs, ∃ y, P x y ∧ Q y) :
    ∃ ys, ys.length = xs.length ∧ (∀ y ∈ ys, Q y) ∧ ∀ z ∈ xs.zip ys, P z.1 z.2 := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,hp,hq⟩ := h x (by simp)
    obtain ⟨ys,hl,ha,hb⟩ := ih (fun z hz => h z (by simp [hz]))
    exact ⟨y::ys,by simp [hl],by simpa [hq] using ha,by simpa [hp] using hb⟩

theorem reads [DecidableEq L] {es : List (Effect L)} (h : ∀ e ∈ es, e.Ok d M ∧ e.wv = none) : Scan d M es := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨ok,eq⟩ := h e (by simp)
    rw [Scan,Effect.advance,eq]
    exact ⟨ok, ih fun z hz => h z (by simp [hz])⟩

theorem registerClocks [DecidableEq R] {A : Type} (x : A → R) (f : A → Nat) (xs : List A) (s : TState R) :
    (xs.foldl (fun z a => z.set (x a) (f a)) s).meets = s.meets ∧
    (xs.foldl (fun z a => z.set (x a) (f a)) s).clu = s.clu := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => exact ih _

/-- A stage consisting just of unit issues contributes no accesses of
its own to the scan. -/
theorem issues [DecidableEq L] {i : AsyncOp} {us : List (List (Access L Nat .unit))}
    (h : Scan d M (us.flatMap unitSteps)) :
    Serial d M ⟨[us.map fun _ => .issue i],us⟩ := by
  have he : (us.map fun _ => Ev.issue (L := L) i).filterMap ownStep = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rfl
  simpa only [Serial,steps,List.flatten_cons,List.flatten_nil,List.append_nil,he] using h

private theorem blockTier {bs : List (Access L Nat .unit)} {t : Nat}
    (h : ∀ b ∈ bs, Real.tier b = t) (n : Nat) :
    bs.filter (fun b => Real.tier b == n) = if t = n then bs else [] := by
  split
  · rename_i he
    exact List.filter_eq_self.mpr fun a ha => beq_iff_eq.mpr ((h _ ha).trans he)
  · rename_i hn
    exact List.filter_eq_nil_iff.mpr fun a ha hy => hn ((h a ha).symm.trans (beq_iff_eq.mp hy))

/-- Operand reads followed by one tier of results (reduction elements
or an MMA result) are already in rank order. -/
theorem grouped {xs ys : List (Access L Nat .unit)} {j : Nat}
    (hx : ∀ b ∈ xs, Real.tier b = 0) (hy : ∀ b ∈ ys, Real.tier b = j)
    (hj : j = 1 ∨ j = 2) :
    unitSteps (xs ++ ys) = (xs ++ ys).map (effect (unitRead (xs ++ ys))) := by
  rcases hj with rfl | rfl <;>
    simp [unitSteps,byTier,List.range_succ,List.filter_append,blockTier hx,blockTier hy]

variable [DecidableEq L]

/-- Plain writes followed by an mbarrier signal (`st.async`'s unit) scan in
order, the signal reading where the writes leave memory. -/
theorem signalled (ws : List (List L × Nat)) (k : Nat) (lm : List L) (u : Upd) (hu : u.obj = true) :
    ∃ v, Scan d M (unitSteps (ws.map (fun (l, y) => (⟨l, .write .weak (y % 2 ^ (8 * k))⟩ : Access L Nat .unit)) ++
      [.signal lm u v])) := by
  generalize hW : ws.map (fun (l, y) => (⟨l, .write .weak (y % 2 ^ (8 * k))⟩ : Access L Nat .unit)) = W
  have hw : ∀ b ∈ W, Real.tier b = 2 := by subst hW; simp [Real.tier]
  have hs : ∀ v, ∀ b ∈ [(Access.signal lm u v : Access L Nat .unit)], Real.tier b = 3 := by
    simp [Access.signal, Real.tier, hu]
  have he : ∀ src : Nat → Val, W.map (effect src) = W.map (effect fun _ => .num 0) := fun _ => by
    subst hW; simp only [List.map_map]; congr 1
  have hws : ∀ N : Mem L, Scan d N (W.map (effect fun _ => .num 0)) := by
    subst hW; clear he hw
    induction ws with
    | nil => exact fun _ => trivial
    | cons _ _ ih => exact fun _ => ⟨okWrite rfl rfl, ih _⟩
  obtain ⟨v, hv⟩ := Mem.read_exists d ((W.map (effect fun _ => .num 0)).foldl Effect.advance M) lm
  refine ⟨v, ?_⟩
  have hst : unitSteps (W ++ [Access.signal lm u v]) =
      (W ++ [Access.signal lm u v]).map (effect (unitRead (W ++ [Access.signal lm u v]))) := by
    simp [unitSteps, byTier, List.range_succ, List.filter_append, blockTier hw, blockTier (hs v)]
  rw [hst, List.map_append, scan_append, he]
  exact ⟨hws M, okRead hv rfl rfl, trivial⟩

/-- Sequence the destinations, choosing fresh inputs for each, including
its signal after its writes. The response carried on each issue may
change, so we allow a new body function. -/
theorem destinations {A B : Type} {xs : List A} {ys : List B}
    {f : A × B → Option (List (Access L Nat .unit))} {us}
    (len : ys.length = xs.length) (hu : (xs.zip ys).mapM f = some us)
    (g : A × B → Option (List (Access L Nat .unit)) := f)
    (choose : ∀ x ∈ xs, ∀ y u, f (x,y) = some u → ∀ N : Mem L,
      ∃ y' u', g (x,y') = some u' ∧ Scan d N (unitSteps u')) :
    ∃ ys' us', ys'.length = xs.length ∧ (xs.zip ys').mapM g = some us' ∧
      Scan d M (us'.flatMap unitSteps) := by
  induction xs generalizing M ys us with
  | nil => exact ⟨[],[],rfl,rfl,trivial⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zip_cons_cons,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at hu
      obtain ⟨u,he,us,hu,_⟩ := hu
      obtain ⟨y',u',he',hscan⟩ := choose x (by simp) y u he M
      obtain ⟨ys',us',len',hu',hs⟩ := ih (M := (unitSteps u').foldl Effect.advance M)
        len hu fun z hz => choose z (by simp [hz])
      refine ⟨y'::ys',u'::us',by simp [len'],?_,?_⟩
      · simp [List.mapM_cons,he',hu']
      · exact hscan.append hs

/-! ## Rechoosing multi-access operands

Loads and the MMA's source reads can take all their operands in one
state. For vector reductions choose each read after the preceding update. -/

theorem stores (xs : List (List L × Nat)) (k : Nat) (sem : Strength Wr) :
    Serial d M ⟨[xs.map fun (l,x) => .acc ⟨l,.write sem (x % 2 ^ (8 * k))⟩],[]⟩ := by
  induction xs generalizing M with
  | nil => trivial
  | cons x xs ih => exact ⟨okWrite rfl rfl,ih⟩

theorem load [DecidableEq R] {env : Env R L} {s z : TState R} {sp k ds a cs ev r}
    (h : loadStep env s sp k ds a cs ev = some (r,z))
    (readEv : ∀ ls v, Mem.Read d M ls v → ∃ e, ownStep (ev ls v) = some e ∧ e.Ok d M ∧ e.wv = none) :
    ∃ cs', Accepted d M fail s (loadStep env s sp k ds a cs' ev) := by
  simp only [loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,ha,ls,he,_⟩ := h
  have hl := elems_length he
  obtain ⟨cs',hc,hload,hread⟩ := series (xs := ls)
    (P := fun fp (y : Val × Nat) => Mem.Read d M fp y.1)
    (Q := fun y => Loaded k y.1 y.2) (fun fp _ => by
      obtain ⟨v,hv⟩ := Mem.read_exists d M fp
      obtain ⟨x,hx⟩ := Loaded.exists k v
      exact ⟨⟨v,x⟩,hv,hx⟩)
  have gg : cs'.length = ds.length ∧ ∀ y ∈ cs', Loaded k y.1 y.2 := ⟨hc.trans hl,hload⟩
  have hg := (Option.guard_eq_some' (p := cs'.length = ds.length ∧
    ∀ y ∈ cs', Loaded k y.1 y.2) ()).mpr gg
  have clocks := registerClocks Prod.fst (fun x => x.2.2) (ds.zip cs') s
  refine ⟨cs',?_⟩
  simp only [loadStep,ha,he,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
  refine ⟨?_,clocks.1,clocks.2,?_⟩
  · apply reads
    intro e he
    simp only [steps,List.flatMap_nil,List.nil_append,List.flatten_cons,List.flatten_nil,
      List.append_nil] at he
    obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e',he',hok⟩ := readEv _ _ (hread p hp)
    obtain rfl := Option.some.inj (h.symm.trans he')
    exact hok
  · constructor <;> first | intro l o y hn | intro n hn
    all_goals
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
      obtain ⟨p,hp,hx⟩ := List.mem_map.mp hn
      obtain ⟨_,he,_⟩ := readEv _ _ (hread p hp)
      rw [hx] at he
      cases he

theorem reduction (k : Nat) (sem : Strength (Rd × Wr)) (o : AtomOp) (f : Nat → List Nat) {ls : List (List L)} (j : Nat) :
    ∃ us : List Val, us.length = ls.length ∧
      Serial d M ⟨[((ls.zip us).zipIdx j).map fun ((l,u),i) => .acc ⟨l,.rmw sem (.atom o (f i) k) none u⟩],[]⟩ := by
  induction ls generalizing M j with
  | nil => exact ⟨[],rfl,trivial⟩
  | cons p ls ih =>
    obtain ⟨v,hv⟩ := Mem.read_exists d M p
    obtain ⟨us,hlen,hs⟩ := ih (M := M.put p (((Upd.atom o (f j) k).eval v).getD v)) (j+1)
    exact ⟨v::us,by simp [hlen],okRead hv rfl rfl,hs⟩

end Lachesis.Exist.Single
