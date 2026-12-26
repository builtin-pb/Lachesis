import Proofs.Exist.Serial
import Proofs.Kit.Lines

/-!
# What a line can be told in a serial run

Evaluate again the actual instruction after changing what it is told. The scan follows the issue order across destinations,
and within a unit follows the tiers of the order used by the realization proof.
-/

namespace Lachesis.Exist.Single

variable {R L : Type} {d : L → Space} {M : Mem L} {fail : Nat}

/-- Replaying this line leaves the meeting counts unchanged. A cancellation
request gets the chosen failure response, and a `launch_dependents` is none that repeats another. -/
def Accepted [DecidableEq L] (d : L → Space) (M : Mem L) (fail : Nat) (s : TState R) : Option (StepOut L × TState R) → Prop
  | some (r,z) => Serial d M r ∧ z.meets = s.meets ∧ z.clu = s.clu ∧
      (∀ l o y, Ev.meet l o y ∉ r.own.flatten) ∧
      (∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → n = fail) ∧ Ev.launchDependents false ∉ r.own.flatten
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

/-- **Values told in turn**: each element of `xs`, known by its key `u`, can be told what its accesses then scan with. -/
theorem inTurn [DecidableEq L] {A V : Type} [Nonempty V] {u : A → Nat} {xs : List A} (nd : (xs.map u).Nodup)
    {P : A → V → Prop} {es : A → V → List (Effect L)} (h : ∀ x ∈ xs, ∀ N, ∃ t, P x t ∧ Scan d N (es x t)) :
    ∃ T : Nat → V, (∀ x ∈ xs, P x (T (u x))) ∧ Scan d M (xs.flatMap fun x => es x (T (u x))) := by
  induction xs generalizing M with
  | nil => exact ⟨fun _ => Classical.arbitrary V,by simp,trivial⟩
  | cons x xs ih =>
    obtain ⟨t,p,k⟩ := h x (by simp) M
    obtain ⟨T,ps,ks⟩ := ih (M := (es x t).foldl Effect.advance M) (List.nodup_cons.1 nd).2 fun y hy => h y (by simp [hy])
    have ne (y) (hy : y ∈ xs) : Function.update T (u x) t (u y) = T (u y) :=
      Function.update_of_ne (fun e => (List.nodup_cons.1 nd).1 (List.mem_map.2 ⟨y,hy,e⟩)) ..
    refine ⟨Function.update T (u x) t,?_,?_⟩
    · simpa [p] using fun y hy => (ne y hy).symm ▸ ps y hy
    · rw [List.flatMap_cons,Function.update_self,
        List.flatMap_congr (g := fun x => es x (T (u x))) fun y hy => by rw [ne y hy]]
      exact k.append ks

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

/-- To change what a line's units are told. -/
theorem retell {P : Told → Prop} {told : Told} (h : ∃ unit, P ⟨told.own,unit,told.ins⟩) : ∃ told, P told :=
  h.elim fun _ h => ⟨_,h⟩

/-- **An instruction's units, told in turn**: each reads only what its own key `u` is told, a signal after its writes. -/
theorem units {A : Type} {xs : List A} {f : (Nat → Nat → Val) → A → Option (List (Access L Nat .unit))} {o : AsyncOp}
    {s z : TState R} (u : A → Nat) (nd : (xs.map u).Nodup) (own : ∀ v w x, v (u x) = w (u x) → f v x = f w x)
    (quiet : ∀ n, o = .tryCancel n → n = fail) (clocks : z.meets = s.meets ∧ z.clu = s.clu)
    {unit : Nat → Nat → Val} {us} (hu : xs.mapM (f unit) = some us)
    (h : ∀ x ∈ xs, ∀ b, f unit x = some b → ∀ N : Mem L, ∃ v b', f v x = some b' ∧ Scan d N (unitSteps b')) :
    ∃ v, Accepted d M fail s ((xs.mapM (f v)).bind fun us => some (⟨[us.map fun _ => .issue o],us⟩,z)) := by
  obtain ⟨T,ps,ks⟩ := inTurn (d := d) (M := M) nd (P := fun x t => (f (fun _ => t) x).isSome)
    (es := fun x t => unitSteps ((f (fun _ => t) x).getD [])) fun x hx N => by
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      have e := (Front.mapM_getElem? hu).2 i
      rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem ((Front.mapM_getElem? hu).1 ▸ hi)] at e
      obtain ⟨v,b',e,k⟩ := h _ hx _ e N
      have e' : f (fun _ => v (u xs[i])) xs[i] = some b' := (own (fun _ => v (u xs[i])) v _ rfl).trans e
      exact ⟨v (u xs[i]),by simp [e'],by simpa [e'] using k⟩
  refine ⟨T,?_⟩
  rw [Front.mapM_some (g := fun x => (f (fun _ => T (u x)) x).getD []) fun x hx => ?_]
  · refine ⟨issues (by rwa [List.flatMap_map]),clocks.1,clocks.2,by simp,fun n hn => quiet n ?_,by simp⟩
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
    obtain ⟨_,_,e⟩ := List.mem_map.1 hn
    exact Ev.issue.inj e
  · obtain ⟨b,hb⟩ := Option.isSome_iff_exists.1 (ps x hx)
    rw [own T (fun _ => T (u x)) x rfl,hb]
    rfl

/-! ## Several reads of one line

A load and an MMA read all their operands in one state; a vector reduction reads each element after the preceding
update. -/

theorem stores (xs : List (List L × Nat)) (k : Nat) (sem : Strength Wr) :
    Serial d M ⟨[xs.map fun (l,x) => .acc ⟨l,.write sem (x % 2 ^ (8 * k))⟩],[]⟩ := by
  induction xs generalizing M with
  | nil => trivial
  | cons x xs ih => exact ⟨okWrite rfl rfl,ih⟩

/-- What each footprint of a list holds, read in one state. -/
theorem held (d : L → Space) (M : Mem L) (fp : Nat → List L) : ∃ v : Nat → Val, ∀ j, Mem.Read d M (fp j) (v j) :=
  ⟨_,fun j => (Mem.read_exists d M (fp j)).choose_spec⟩

theorem load [DecidableEq R] {env : Env R L} {s z : TState R} {told pick sp k ds a ev r}
    (h : loadStep env s told pick sp k ds a ev = some (r,z))
    (readEv : ∀ ls v, Mem.Read d M ls v → ∃ e, ownStep (ev ls v) = some e ∧ e.Ok d M ∧ e.wv = none) :
    ∃ told, Accepted d M fail s (loadStep env s told pick sp k ds a ev) := by
  simp only [loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,ha,ls,he,_⟩ := h
  obtain ⟨v,hv⟩ := held d M fun j => ls.getD j []
  have clocks := registerClocks Prod.fst (fun x => (v x.2).loaded k (pick.num x.2)) ds.zipIdx s
  have known {x} (hx : x ∈ (ls.zipIdx.map fun (l,j) => ev l (v j))) :
      ∃ e, ownStep x = some e ∧ e.Ok d M ∧ e.wv = none := by
    obtain ⟨⟨l,j⟩,hp,rfl⟩ := List.mem_map.mp hx
    refine readEv _ _ ?_
    have := hv j
    rwa [List.getD_eq_getElem?_getD,List.mem_zipIdx_iff_getElem?.1 hp] at this
  refine ⟨⟨v,told.unit,told.ins⟩,?_⟩
  simp only [loadStep,ha,he,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
  refine ⟨?_,clocks.1,clocks.2,fun l o y hn => ?_,fun n hn => ?_,fun hn => ?_⟩
  · apply reads
    intro e he
    simp only [steps,List.flatMap_nil,List.nil_append,List.flatten_cons,List.flatten_nil,
      List.append_nil] at he
    obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp he
    obtain ⟨e',he',hok⟩ := known hx
    obtain rfl := Option.some.inj (h.symm.trans he')
    exact hok
  all_goals
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
    obtain ⟨_,he,_⟩ := known hn
    cases he

theorem reduction (k : Nat) (sem : Strength (Rd × Wr)) (o : AtomOp) (f : Nat → List Nat) (ls : List (List L)) :
    ∃ v : Nat → Val, Serial d M ⟨[ls.zipIdx.map fun (l,i) => .acc ⟨l,.rmw sem (.atom o (f i) k) none (v i)⟩],[]⟩ := by
  obtain ⟨v,-,h⟩ := inTurn (d := d) (M := M) (u := Prod.snd) (xs := ls.zipIdx) (P := fun _ _ => True)
    (es := fun (l,i) v => [effect Empty.elim (⟨l,.rmw sem (.atom o (f i) k) none v⟩ : Access L Empty .thread)])
    (by simpa using List.nodup_range') fun x _ N => by
      obtain ⟨v,hv⟩ := Mem.read_exists d N x.1
      exact ⟨v,trivial,okRead hv rfl rfl,trivial⟩
  refine ⟨v,?_⟩
  simpa [Serial,steps,List.filterMap_map,List.flatMap_singleton',← List.map_eq_flatMap,Function.comp_def,ownStep] using h

end Lachesis.Exist.Single
