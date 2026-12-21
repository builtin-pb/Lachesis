import Proofs.Kit.Realizable.Front.Launch
import Proofs.Kit.Realizable.Front.PollTable
import Proofs.Kit.Realizable.Front.PollLoops

/-!
# From the instruction table to a decoded line

A successful opcode lookup selects one table entry. Reading statements
grows an array of outputs of these entries. Resolving labels changes
branch operands only. The second pass over this array can therefore use
the loop reader's guarantee at every position.
-/

namespace Lachesis.Realizable.Reader

open Front Layout

variable {α β : Type}

/-- A property of a loop accumulator preserved by every successful
iteration, including the one that breaks. Applies to both body passes. -/
theorem for_ok {m : Type → Type} [Monad m]
    (ok : {γ : Type} → m γ → γ → Prop)
    (ret : ∀ {γ : Type} {a b : γ}, ok (pure a) b → a = b)
    (seq : ∀ {γ δ : Type} {u : m γ} {f : γ → m δ} {x}, ok (u >>= f) x →
      ∃ y, ok u y ∧ ok (f y) x)
    (P : β → Prop) {xs : List α} {a b : β} {f : α → β → m (ForInStep β)}
    (h : ok (forIn xs a f) b) (ha : P a)
    (step : ∀ x a, P a → ∀ y, ok (f x a) y → match y with | .done a | .yield a => P a) :
    P b := by
  induction xs generalizing a with
  | nil =>
    rw [List.forIn_nil] at h
    exact ret h ▸ ha
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨y,hy,h⟩ := seq h
    have py := step x a ha y hy
    cases y with
    | done b => exact ret h ▸ py
    | yield b => exact ih h py

private theorem selects {xs : List (Nat × Form)} {b : Option (Nat × Form)}
    (h : ∀ p ∈ xs, Emits p.2) (hb : ∀ p ∈ b, Emits p.2)
    {f : Option (Nat × Form) → Nat × Form → Option (Nat × Form)}
    (sel : ∀ b p, f b p = b ∨ f b p = some p) :
    ∀ p ∈ xs.foldl f b, Emits p.2 := by
  induction xs generalizing b with
  | nil => exact hb
  | cons p xs ih =>
    rw [List.foldl_cons]
    obtain ⟨hp,h⟩ := List.forall_mem_cons.mp h
    refine ih h ?_
    rcases sel b p with he | he
    · rw [he]; exact hb
    · rw [he]; simpa using hp

private theorem lookup_ok {op f qs} (h : lookupForm table op = some (f,qs)) : Emits f := by
  unfold lookupForm at h
  extract_lets +onlyGivenNames hits at h
  have hh : ∀ p ∈ hits, Emits p.2 := by
    intro p hp
    obtain ⟨⟨k,g⟩,hg,hg'⟩ := List.mem_filterMap.mp hp
    dsimp only at hg'
    split at hg'
    · cases hg'; exact table_ok _ hg
    · cases hg'
  split at h
  · rename_i n g he
    cases h
    refine selects hh (b := none) (by simp) ?_ (n,f) he
    intros; split <;> simp
  · cases h

private def Got (f : DM α) (x : α) := ∃ s t, f.run s = .ok (x,t)

private theorem got_bind {u : DM α} {f : α → DM β} {x}
    (h : Got (u >>= f) x) : ∃ y, Got u y ∧ Got (f y) x := by
  obtain ⟨s,t,h⟩ := h
  rw [StateT.run_bind] at h
  obtain ⟨⟨a,b⟩,ha,hb⟩ := bind_ok.mp h
  exact ⟨a,⟨s,b,ha⟩,b,t,hb⟩

private theorem got_pure {a b : α} (h : Got (pure a) b) : a = b := by
  obtain ⟨_,_,h⟩ := h
  exact (Prod.mk.inj (Except.ok.inj h)).1

private theorem got_throw {e : String} {x : α} (h : Got (throw e) x) : False := by
  obtain ⟨_,_,h⟩ := h
  cases h

private theorem got_catch {u : DM α} {msg : String → String} {x}
    (h : Got (tryCatch u (fun e => throw (msg e))) x) : Got u x := by
  obtain ⟨s,t,h⟩ := h
  change Except.tryCatch (u.run s) (fun e => .error (msg e)) = .ok (x,t) at h
  cases hu : u.run s with
  | error e => rw [hu] at h; cases h
  | ok y =>
    rw [hu] at h
    exact ⟨s,t,hu.trans h⟩

/-- A statement's reading, its cache policy's line put first when hinted (`readStmt`): the policy line is raw. -/
private theorem reader_ok {f : Form} {hinted : Bool} {last : Option Opd} {env s o r}
    (hf : Emits f)
    (h : Got (((do
        let o ← f
        done
        if !hinted then return o
        let .ins is := o | throw "a cache_policy on an instruction that lowers to no line of its own"
        let some p := last | throw "a cache_policy expected"
        pure (.ins (.policy (← srcOf (.b 64) p) :: is)) : Form).run env).run s) (o,r)) : Output o := by
  obtain ⟨u,v,h⟩ := h
  have h' : Gets _ o := ⟨env,s,u,r,v,h⟩
  obtain ⟨a,ha,h⟩ := gets_bind h'
  obtain ⟨_,_,h⟩ := gets_bind h
  have ho := hf a ha
  cases hinted
  · exact gets_pure h ▸ ho
  · cases a with
    | ins is =>
      cases last with
      | none => exact (gets_throw h).elim
      | some p =>
        obtain ⟨_,_,h⟩ := gets_bind h
        cases gets_pure h
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · trivial
        · exact ho i hi
    | _ => exact (gets_throw h).elim

private theorem stmt_ok {E st g o r} (h : Got (readStmt table E st) (g,o,r)) : Output o := by
  unfold readStmt at h
  split at h
  swap
  · exact (got_throw h).elim
  rename_i f qs he
  have hf := lookup_ok he
  dsimp only at h
  split at h
  · obtain ⟨_,_,h⟩ := got_bind h
    obtain ⟨_,_,h⟩ := got_bind h
    obtain ⟨⟨v,w⟩,hv,h⟩ := got_bind h
    split at h
    · exact (got_throw h).elim
    · split at h
      · exact (got_throw h).elim
      · cases got_pure h
        exact reader_ok hf (got_catch hv)
    · cases got_pure h
      exact reader_ok hf (got_catch hv)
  · obtain ⟨_,_,h⟩ := got_bind h
    obtain ⟨⟨v,w⟩,hv,h⟩ := got_bind h
    split at h
    · exact (got_throw h).elim
    · split at h
      · exact (got_throw h).elim
      · cases got_pure h
        exact reader_ok hf (got_catch hv)
    · cases got_pure h
      exact reader_ok hf (got_catch hv)

set_option maxHeartbeats 800000 in
theorem body_ok {fuel E V F n vs body nb C top s s' l n' k v' fr b}
    (h : (readBody E V F n vs body nb C fuel top).run s = .ok ((b,l,n',k,v',fr),s')) : Good b.code := by
  induction fuel using Nat.strong_induction_on generalizing E V F n vs body nb C top s s' l n' k v' fr b with
  | _ fuel ih =>
  have hh : Got (readBody E V F n vs body nb C fuel top) (b,l,n',k,v',fr) := ⟨s,s',h⟩
  unfold readBody at hh
  obtain ⟨u,hu,h⟩ := got_bind hh
  have good : ∀ p ∈ u.2.2.2.2.2.2.1, Output p.1.2 := by
    refine for_ok (m := DM) (@Got) (@got_pure) (@got_bind) (fun u => ∀ p ∈ u.2.2.2.2.2.2.1, Output p.1.2)
      hu (by simp) ?_
    intro it a ha y hy
    cases it
    case stmt st =>
      dsimp only at hy
      split at hy
      · -- a call of the module's function, inlined: the callee's code is good by induction
        repeat' first
          | (obtain ⟨_,hthrow,_⟩ := got_bind hy; exact (got_throw hthrow).elim)
          | split at hy
          | obtain ⟨_,hrec,hy⟩ := got_bind hy
        all_goals
          obtain rfl := got_pure hy
          obtain ⟨_,_,hr⟩ := ‹Got (readBody _ _ _ _ _ _ _ _ _ _) _›
          have hb := ih _ (by omega) hr
          intro p hp
          rcases Array.mem_append.mp hp with hp | hp
          · rcases Array.mem_append.mp hp with hp | hp
            · rcases Array.mem_append.mp hp with hp | hp
              · exact ha p hp
              · rcases List.mem_append.mp (List.mem_toArray.mp hp) with hp | hp
                · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp; trivial
                · obtain rfl := List.mem_singleton.mp hp
                  intro i hi; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; trivial
            · obtain ⟨q,hq,rfl⟩ := Array.mem_map.mp hp
              dsimp only
              split
              · trivial
              · exact hb q hq
          · obtain rfl := Array.mem_singleton.mp hp
            intro i hi; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; trivial
      · obtain ⟨⟨g,o,r⟩,hr,hy⟩ := got_bind hy
        have ho := stmt_ok hr
        obtain rfl := got_pure hy
        change ∀ p ∈ _root_.Array.push _ ((g,o), _), Output p.1.2
        intro x hx
        rcases Array.mem_push.mp hx with hx | rfl
        · exact ha x hx
        · exact ho
    case decl d =>
      dsimp only at hy
      repeat' first
        | obtain ⟨_,_,hy⟩ := got_bind hy
        | split at hy
      all_goals obtain rfl := got_pure hy; exact ha
    all_goals obtain rfl := got_pure hy; exact ha
  cases got_pure h
  intro x hx
  obtain ⟨⟨⟨g,o⟩,q⟩,hm,rfl⟩ := Array.mem_map.mp hx
  have he := good _ hm
  cases q <;> cases o <;> first | exact True.intro | exact he

/-! ## Checked loops at a thread's program counter

A pass of bodyLines emits a recognized loop, or the readings of a
statement, or an ordinary test. Resolving a branch and inserting the
launch writes do not produce loops. -/

private def LineOk : Line → Prop
  | .ins _ i => Checked i
  | _ => True

private def LinesOk (a : Array Line) := ∀ l ∈ a, LineOk l

private theorem extend {a : Array Line} {ls : List Line} (ha : LinesOk a)
    (hl : ∀ l ∈ ls, LineOk l) : LinesOk (a ++ ls.toArray) := by
  intro l h
  rcases Array.mem_append.mp h with h | h
  · exact ha _ h
  · exact hl _ (by simpa using h)

private theorem ordinary {o : Out} {g : Guard Reg} (h : Output o) :
    ∀ l ∈ (match o with
      | .ins is => is.map (Line.ins g)
      | .bra l => [Line.bra g l]
      | .brx i t => [Line.brx g i t]
      | .query qs _ sc d a ph x h => (qs ++ [Instr.test sc d a ph x h]).map (Line.ins g)
      | .ret => [Line.ins g .exit]), LineOk l := by
  cases o with
  | ins is =>
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    exact (h i hi).checked
  | query qs =>
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp hi with hi | hi
    · exact (h i hi).checked
    · obtain rfl := List.mem_singleton.mp hi
      simp [LineOk,Checked,Raw]
  | _ => simp [LineOk,Checked,Raw]

private theorem lines_ok {code labels ls ps} (good : Good code)
    (h : bodyLines code labels = .ok (ls,ps)) : ∀ l ∈ ls, LineOk l := by
  unfold bodyLines at h
  obtain ⟨⟨out,pos,pc⟩,hloop,he⟩ := bind_ok.mp h
  cases pure_ok.mp he
  have ok : LinesOk out := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
    refine for_ok (m := Except String) (fun u x => u = .ok x)
      (fun h => pure_ok.mp h) (fun h => bind_ok.mp h)
      (fun s => LinesOk s.1) hloop (by simp [LinesOk]) ?_
    rintro q ⟨a,b,c⟩ ha y hy
    dsimp only at hy
    split at hy
    swap
    · cases pure_ok.mp hy
      exact ha
    rename_i g o hc
    obtain ⟨_ | ⟨is,k⟩,hl,hy⟩ := bind_ok.mp hy
    · have ho : Output o := good _ (Array.mem_of_getElem? hc)
      cases pure_ok.mp hy
      exact extend ha (ordinary ho)
    · cases pure_ok.mp hy
      refine extend ha ?_
      intro l hm
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      split at hl
      · exact loop_ok good hl i hi
      · cases hl
  exact fun l hl => ok l (by simpa using hl)

private theorem checked_map {xs : List Line} {ys : List (Guard Reg × Instr Reg)}
    {f : Line → Except String (Guard Reg × Instr Reg)}
    (h : xs.mapM f = .ok ys) (ok : ∀ x ∈ xs, LineOk x)
    (step : ∀ x, LineOk x → ∀ y, f x = .ok y → Checked y.2) :
    ∀ p ∈ ys, Checked p.2 := by
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    obtain ⟨zs,hz,h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp ok
    exact List.forall_mem_cons.mpr ⟨step x hx y hy,ih hz hs⟩

private theorem code_ok {b : Body} {code ys} (ok : Good b.code)
    (h : codeOf [b] = .ok (code,ys)) : ∀ p ∈ code, Checked p.2 := by
  unfold codeOf at h
  have h := skip_if h (fun e => by cases e)
  obtain ⟨v,hv,h⟩ := bind_ok.mp h
  rw [List.forIn_cons] at hv
  obtain ⟨r,hr,hv⟩ := bind_ok.mp hv
  obtain ⟨⟨ls,ps⟩,hl,hr⟩ := bind_ok.mp hr
  cases pure_ok.mp hr
  cases hv
  have hs := lines_ok ok hl
  obtain ⟨us,hu,h⟩ := bind_ok.mp h
  cases pure_ok.mp h
  simp only [Array.toList_push,List.nil_append,List.flatMapM_cons,
    List.flatMapM_nil,pure_bind,List.append_nil] at hu
  obtain ⟨zs,hz,hu⟩ := bind_ok.mp hu
  obtain ⟨out,ho,hz⟩ := bind_ok.mp hz
  cases pure_ok.mp hz
  cases pure_ok.mp hu
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · refine checked_map ho hs ?_ p hp
    rintro l h ⟨g,i⟩ he
    cases l with
    | ins g i => cases pure_ok.mp he; exact h
    | bra g s =>
      obtain ⟨_,_,he⟩ := bind_ok.mp he
      cases pure_ok.mp he
      trivial
    | brx g idx t =>
      dsimp only at he
      split at he
      · obtain ⟨_,_,he⟩ := bind_ok.mp he
        cases pure_ok.mp he
        trivial
      · cases he
  · obtain rfl := List.mem_singleton.mp hp
    trivial

theorem decoded_body {text : String} {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    ∀ p ∈ d.body, Checked p.2 :=
  (decoded hd).2 Checked (fun hb hc => code_ok (body_ok hb) hc)

theorem decoded_line {text : String} {d : KDecoded} (hd : decodeKernelText text = .ok d)
    {ℓ : KLaunch} {c t n : Nat} {g i} (h : (ℓ.env d c t).code[n]? = some (g,i)) : Checked i := by
  exact decoded_body hd _ (List.mem_of_getElem? h)

end Lachesis.Realizable.Reader
