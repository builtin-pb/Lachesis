import Proofs.Kit.Realizable.Front.LayoutDecode

/-!
# Operand guarantees of the statement reader

Only the load and atomic forms can supply the poll of a numeric loop.
Prove this on the actual table and derive the widths and windows of
those two forms from the qualifier lookups. A multicast mask on a
bulk copy also determines its source and destination windows.
-/

namespace Lachesis.Realizable.Reader

open Front

/-- Operands and windows before loop recognition. No form itself emits
a recognized numeric loop. -/
def Raw : Instr Reg → Prop
  | .ld _ w k .. => w ≠ .sp .tmem ∧ 0 < k
  | .atom _ w k .cas .. => w ≠ .sp .tmem ∧ (k = 4 ∨ k = 8)
  | .cpBulk dw sw _ _ _ _ cm _ => cm.isSome → dw = .cluster ∧ sw = .sp .global
  | .spin .. | .casSpin .. => False
  | _ => True

def Output : Out → Prop
  | .ins xs | .query xs .. => ∀ i ∈ xs, Raw i
  | _ => True

def Gets {α : Type} (f : R α) (x : α) : Prop :=
  ∃ env s d s' d', ((f.run env).run s).run d = .ok ((x,s'),d')

variable {α β : Type} {u : R α} {f : α → R β} {x : β}

theorem gets_bind (h : Gets (u >>= f) x) : ∃ y, Gets u y ∧ Gets (f y) x := by
  obtain ⟨env,s,d,s',d',h⟩ := h
  rw [ReaderT.run_bind,StateT.run_bind,StateT.run_bind] at h
  obtain ⟨⟨⟨y,t⟩,d₀⟩,hu,hf⟩ := Layout.bind_ok.mp h
  exact ⟨y,⟨env,s,d,t,d₀,hu⟩,env,t,d₀,s',d',hf⟩

theorem gets_pure {a : α} {b} (h : Gets (pure a) b) : a = b := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  exact (Prod.mk.inj (Prod.mk.inj (Except.ok.inj h)).1).1

theorem gets_throw {e : String} {a : α} (h : Gets (throw e) a) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  cases h

def Emits (f : Form) : Prop := ∀ o, Gets f o → Output o

theorem skip {k : α → Form} (h : ∀ a, Emits (k a)) : Emits (u >>= k) := by
  intro o ho
  obtain ⟨a,_,ha⟩ := gets_bind ho
  exact h a o ha

theorem returns {o : Out} (h : Output o) : Emits (pure o) := by
  intro x hx
  exact gets_pure hx ▸ h

/-- Returning code after a space window's sizing code (`spaceWindow_bind`). -/
theorem returns_after {sized xs : List (Instr Reg)} (h : ∀ i ∈ sized, Raw i) (g : Output (.ins xs)) :
    Emits (pure (.ins (sized ++ xs))) :=
  returns fun i hi => (List.mem_append.mp hi).elim (h i) (g i)

theorem abort {s : String} : Emits (throw s) := fun _ h => (gets_throw h).elim

theorem refused {s : String} : Emits (refuse s) := abort

theorem notCovered : Emits uncovered := abort

theorem guarded {p : Prop} [Decidable p] {u : R Unit} {k : Unit → Form} (h : Emits (k ())) :
    Emits (if p then u >>= k else k ()) := by
  split
  · exact skip (fun _ => h)
  · exact h

theorem branches {p : Prop} [Decidable p] {a b : Form} (h : Emits a) (g : Emits b) :
    Emits (if p then a else b) := by split <;> assumption

theorem failed {k : α → Form} {e : String} : Emits ((throw e : R α) >>= k) := by
  intro o ho
  obtain ⟨_,h,_⟩ := gets_bind ho
  exact (gets_throw h).elim

/-- A window's sizing code (`windowOf`: the `.shared::cluster` window's CTA count times one CTA's part) is an `.alu`. -/
theorem windowOf_raw {s : Space} {own : Bool} {a b c : Src Reg} {sized : List (Instr Reg)}
    (h : Gets (windowOf s own) (some (a, b, c, sized))) : ∀ i ∈ sized, Raw i := by
  unfold windowOf at h
  split at h
  · split at h
    · obtain ⟨⟩ := gets_pure h; simp
    · split at h
      · obtain ⟨⟩ := gets_pure h; simp
      · obtain ⟨_,-,h⟩ := gets_bind h
        split at h
        · obtain ⟨_,-,h⟩ := gets_bind h
          obtain ⟨_,-,h⟩ := gets_bind h
          obtain ⟨⟩ := gets_pure h; simp [Raw]
        · exact (gets_throw h).elim
  · obtain ⟨⟩ := gets_pure h

/-- A space window's sizing code (`spaceWindow`) is its window's (`windowOf_raw`). -/
theorem spaceWindow_raw {s : Space} {a b c : Src Reg} {sized : List (Instr Reg)}
    (h : Gets spaceWindow (s, some (a, b, c, sized))) : ∀ i ∈ sized, Raw i := by
  unfold spaceWindow at h
  obtain ⟨⟨s',own⟩,-,h⟩ := gets_bind h
  split at h
  obtain ⟨_,hw,h⟩ := gets_bind h
  obtain ⟨⟩ := gets_pure h
  exact windowOf_raw hw

/-- A form reading a window (`windowOf`) emits only `Raw` instructions if it does for each window whose sizing code does. -/
theorem windowOf_bind {s : Space} {own : Bool} {k : Option (Src Reg × Src Reg × Src Reg × List (Instr Reg)) → Form}
    (unplaced : Emits (k none))
    (placed : ∀ a b c sized, (∀ i ∈ sized, Raw i) → Emits (k (some (a, b, c, sized)))) :
    Emits (windowOf s own >>= k) := by
  intro o ho
  obtain ⟨w,hw,ho⟩ := gets_bind ho
  rcases w with _ | ⟨a,b,c,sized⟩
  · exact unplaced o ho
  · exact placed a b c sized (windowOf_raw hw) o ho

/-- A form reading a space window (`spaceWindow`) emits only `Raw` instructions if it does for each window whose sizing code does. -/
theorem spaceWindow_bind {k : Space × Option (Src Reg × Src Reg × Src Reg × List (Instr Reg)) → Form}
    (unplaced : ∀ s, Emits (k (s, none)))
    (placed : ∀ s a b c sized, (∀ i ∈ sized, Raw i) → Emits (k (s, some (a, b, c, sized)))) :
    Emits (spaceWindow >>= k) := by
  intro o ho
  obtain ⟨⟨s,w⟩,hw,ho⟩ := gets_bind ho
  rcases w with _ | ⟨a,b,c,sized⟩
  · exact unplaced s o ho
  · exact placed s a b c sized (spaceWindow_raw hw) o ho

/-- A conversion's lines (`cvtaInto`) are its window's sizing lines and `.alu`s, whatever their destination. -/
theorem cvtaInto_raw {toS : Bool} {win : Option (Src Reg × Src Reg × Src Reg × List (Instr Reg))} {a : Src Reg}
    {f : Reg → List (Instr Reg)} (hw : ∀ i ∈ (win.map (·.2.2.2)).getD [], Raw i)
    (h : Gets (cvtaInto toS win a) f) : ∀ d, ∀ i ∈ f d, Raw i := by
  unfold cvtaInto at h
  rcases win with _ | ⟨_,_,_,sized⟩
  · obtain ⟨⟩ := gets_pure h; simp [Raw]
  · obtain ⟨_,-,h⟩ := gets_bind h
    obtain ⟨_,-,h⟩ := gets_bind h
    obtain ⟨_,-,h⟩ := gets_bind h
    obtain ⟨⟩ := gets_pure h
    intro d i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hw i hi
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      iterate 3 trivial
      split <;> trivial

/-- A form converting an address (`cvtaInto`) emits only `Raw` instructions if it does for each conversion's lines. -/
theorem cvtaInto_bind {toS : Bool} {win : Option (Src Reg × Src Reg × Src Reg × List (Instr Reg))} {a : Src Reg}
    {k : (Reg → List (Instr Reg)) → Form} (hw : ∀ i ∈ (win.map (·.2.2.2)).getD [], Raw i)
    (h : ∀ f, (∀ d, ∀ i ∈ f d, Raw i) → Emits (k f)) : Emits (cvtaInto toS win a >>= k) := by
  intro o ho
  obtain ⟨f,hf,ho⟩ := gets_bind ho
  exact h f (cvtaInto_raw hw hf) o ho

/-- Returning a conversion's lines (`cvtaInto_bind`). -/
theorem returns_lines {f : Reg → List (Instr Reg)} {d : Reg} (h : ∀ d, ∀ i ∈ f d, Raw i) :
    Emits (pure (.ins (f d))) :=
  returns (h d)

/-- An mbarrier address's lines (`mbMem`) are a generic address's conversion (`cvtaInto`) or none. -/
theorem mbMem_raw {xs : List (String × Win)} {g w : Win} {ls : List (Instr Reg)} {a : Src Reg}
    (h : Gets (mbMem xs g) (w, ls, a)) : ∀ i ∈ ls, Raw i := by
  unfold mbMem at h
  obtain ⟨_,-,h⟩ := gets_bind h
  obtain ⟨_,-,h⟩ := gets_bind h
  split at h
  · obtain ⟨_,-,h⟩ := gets_bind h
    obtain ⟨⟩ := gets_pure h
    simp
  · obtain ⟨_,-,h⟩ := gets_bind h
    obtain ⟨_,-,h⟩ := gets_bind h
    obtain ⟨win,hw,h⟩ := gets_bind h
    obtain ⟨_,hi,h⟩ := gets_bind h
    obtain ⟨⟩ := gets_pure h
    refine cvtaInto_raw ?_ hi _
    rcases win with _ | ⟨_,_,_,_⟩
    · simp
    · exact windowOf_raw hw

/-- A form reading an mbarrier address (`mbMem`) emits only `Raw` instructions if it does for each address's lines. -/
theorem mbMem_bind {xs : List (String × Win)} {g : Win} {k : Win × List (Instr Reg) × Src Reg → Form}
    (h : ∀ w ls a, (∀ i ∈ ls, Raw i) → Emits (k (w, ls, a))) : Emits (mbMem xs g >>= k) := by
  intro o ho
  obtain ⟨⟨w,ls,a⟩,hm,ho⟩ := gets_bind ho
  exact h w ls a (mbMem_raw hm) o ho

/-- The lines of `min` and `max` (`pickOf`), and so of a `tcgen05.ld.red`'s reduction (`tcRed`), are `.alu`s. -/
theorem pickOf_raw {hi nan ftz abs f k d xs} {ls : List (Instr Reg)} (h : Gets (pickOf hi nan ftz abs f k d xs) ls) :
    ∀ i ∈ ls, Raw i := by
  unfold pickOf at h
  dsimp only at h
  split at h
  · obtain rfl := gets_pure h
    simp [Raw]
  · obtain ⟨_, _, h⟩ := gets_bind h
    obtain rfl := gets_pure h
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; trivial
    · rw [List.mem_singleton.mp hi]; trivial

theorem pickOf_bind {hi nan ftz abs f k d xs} {g : List (Instr Reg) → Form}
    (h : ∀ ls, (∀ i ∈ ls, Raw i) → Emits (g ls)) : Emits (pickOf hi nan ftz abs f k d xs >>= g) := by
  intro o ho
  obtain ⟨ls, hl, ho⟩ := gets_bind ho
  exact h ls (pickOf_raw hl) o ho

theorem tcRed_bind {ds : List Reg} {g : List (Instr Reg) → Form}
    (h : ∀ ls, (∀ i ∈ ls, Raw i) → Emits (g ls)) : Emits (tcRed ds >>= g) := by
  intro o ho
  obtain ⟨ls, hl, ho⟩ := gets_bind ho
  unfold tcRed at hl
  iterate 5 obtain ⟨_, _, hl⟩ := gets_bind hl
  exact h ls (pickOf_raw hl) o ho

theorem nil_bind {g : List (Instr Reg) → Form} (h : Emits (g [])) : Emits (pure [] >>= g) := by
  intro o ho
  obtain ⟨_, hl, ho⟩ := gets_bind ho
  obtain rfl := gets_pure hl
  exact h o ho

scoped macro "checkForms" : tactic => `(tactic|
  repeat' first
  | with_reducible apply guarded
  | with_reducible apply branches
  | with_reducible exact failed
  | with_reducible apply spaceWindow_bind <;> intros
  | with_reducible apply windowOf_bind <;> intros
  | with_reducible apply mbMem_bind; intros
  | with_reducible apply pickOf_bind; intros
  | with_reducible apply tcRed_bind; intros
  | with_reducible apply nil_bind
  | with_reducible apply cvtaInto_bind; simp_all; intros
  | with_reducible apply returns; simp only [Output]; assumption
  | with_reducible apply returns_lines; assumption
  | with_reducible apply skip; intro x
  | with_reducible apply returns_after; assumption; simp [Output,Raw,predInto]
  | with_reducible apply returns; (try split_ifs) <;> simp [Output,Raw,predInto,amount]
  | with_reducible exact refused
  | with_reducible exact notCovered
  | with_reducible exact abort
  | dsimp only
  | split)

theorem alu_safe (o dt sts) : Emits (alu o dt sts) := by
  unfold alu
  checkForms

theorem mixed_safe (o e m) : Emits (mixed o e m) := by
  unfold mixed
  checkForms
  all_goals rintro _ (⟨_, _, _, rfl⟩ | rfl) <;> trivial

theorem flt_safe (o t) : Emits (fltArith o t) := by
  unfold fltArith
  checkForms
  all_goals first | exact alu_safe _ _ _ | exact mixed_safe _ _ _

theorem compare_safe (st v d) : Emits (Front.compare st v d) := by
  unfold Front.compare
  checkForms
  all_goals first
    | rintro _ (⟨_, rfl | rfl⟩ | rfl) <;> trivial
    | rintro _ (⟨_, rfl | rfl⟩ | rfl | rfl) <;> trivial
    | rintro _ (⟨_, _, rfl | rfl⟩ | rfl) <;> trivial
    | rintro _ (⟨_, _, rfl | rfl⟩ | rfl | rfl) <;> trivial

theorem mov_safe : Emits mov := by
  unfold mov
  checkForms

theorem cvtUe8m0_safe : Emits cvtUe8m0 := by
  unfold cvtUe8m0
  checkForms

theorem cvtRs_safe : Emits cvtRs := by
  unfold cvtRs
  checkForms

theorem cvtPack_safe : Emits cvtPack := by
  unfold cvtPack
  checkForms

theorem redAsync_safe : Emits redAsync := by
  unfold redAsync
  checkForms

theorem stAsync_safe : Emits stAsync := by
  unfold stAsync
  checkForms

theorem tcMma_safe : Emits tcMma := by
  unfold tcMma
  with_reducible apply skip
  intro ws
  with_reducible apply skip
  intro g
  -- Check the operand reader once for every kind, before splitting on the kind and scale qualifiers.
  extract_lets msg half operands kinds halfKind
  have safe (k) : Emits (operands k) := by
    unfold operands
    checkForms
  clear_value operands
  unfold halfKind kinds
  checkForms
  all_goals apply safe

end Lachesis.Realizable.Reader
