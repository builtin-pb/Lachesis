import Proofs.Snapshot.Fp8Gemm.Valid.Cells
import Proofs.Snapshot.Fp8Gemm.Valid.Placed

/-! # What each location holds

Every write leaves at a location a value of the location's kind: at a meeting's instance a count, at a named barrier a
state whose arrivals name one form, at an allocator its units, at every other byte outside the barriers' words data. So
an access of data reads data, and each step of a word finds the state it needs. -/
namespace Lachesis.Gemm.Valid
open Front Project Flow Warp Traffic Output

/-- The form that every arrival at a named barrier gives. -/
def form (b : BarId) : Nat × Option AluOp := (if b = Crews.name true then 160 else 128,none)

/-- A byte of a barrier's word. -/
def control (l : Loc) : Prop := ∃ c j, j < 344 ∧ l = octet c j

/-- The values of a location. -/
def Kind (l : Loc) (x : Val) : Prop := match l with
  | .meet .. | .cround .. => ∃ n, x = .arrived n
  | .bar _ b => ∃ s, x = .bar s ∧ (s.arrived = 0 ∨ s.form = form b)
  | .alloc _ => ∃ s, x = .tmem s
  | .wg .. => x = .wg 0 0
  | .cell .. => True
  | l => ¬control l → x.obj = false

/-- A step of a word keeps the word's kind; at a barrier or a meeting it has a result. -/
theorem steps {l : Loc} {o : Strength (Rd × Wr)} {up : Upd} {bl : Option (Use .thread)} {y x : Val} (fit : Words.fits l (.rmw o up bl y))
    (same : ∀ c b k z n w, l = .bar c b → up = .bar k z n w → k = form b) (kind : Kind l x) (no : ∀ c g, l ≠ .wg c g) :
    Kind l ((up.eval x).getD x) ∧ ((∀ u, l ≠ .alloc u) → (up.eval x).isSome) := by
  cases l <;> try first | (cases fit) | exact absurd rfl (no _ _)
  case bar c b =>
    obtain ⟨s,rfl,ok⟩ := kind
    cases up <;> cases fit
    rename_i k z n w
    obtain rfl := same c b k z n w rfl rfl
    have can : ∃ s', s.arrive (form b) z n w = some s' ∧ (s'.arrived = 0 ∨ s'.form = form b) := by
      unfold BarState.arrive
      rw [ite_eq_left ok]
      dsimp only
      split
      · exact ⟨_,rfl,.inl rfl⟩
      exact ⟨_,rfl,.inr rfl⟩
    obtain ⟨s',eq,ok'⟩ := can
    simp only [Upd.eval,eq,Option.map_some,Option.getD_some,Option.isSome_some,implies_true,and_true]
    exact ⟨s',rfl,ok'⟩
  case cround =>
    obtain ⟨n,rfl⟩ := kind
    cases up <;> cases fit
    exact ⟨⟨_,rfl⟩,fun _ => rfl⟩
  case meet =>
    obtain ⟨n,rfl⟩ := kind
    cases up <;> cases fit
    exact ⟨⟨_,rfl⟩,fun _ => rfl⟩
  case alloc u =>
    obtain ⟨s,rfl⟩ := kind
    refine ⟨?_,fun no => absurd rfl (no u)⟩
    cases up <;> cases fit
    all_goals simp only [Upd.eval]
    all_goals try split
    all_goals exact ⟨_,rfl⟩

/-- What a word's reader waits for has an answer. -/
theorem waits {l : Loc} {o : Strength Rd} {u : Use .thread} {y x : Val} (fit : Words.fits l (.read o u y)) (kind : Kind l x) (no : ∀ u, l ≠ .alloc u) :
    ∃ c, u = .wait c ∧ (c.eval x).isSome := by
  cases l <;> try first | (cases fit) | exact absurd rfl (no _)
  all_goals
    obtain ⟨n,h⟩ := kind
    first | subst h | obtain ⟨rfl,_⟩ := h
    obtain ⟨c,rfl⟩ : ∃ c, u = .wait c := by cases u <;> first | exact ⟨_,rfl⟩ | cases fit
    cases c <;> cases fit
    exact ⟨_,rfl,rfl⟩

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} {e : E}

theorem initial (v : View h runs G) (init : G.IsInit e) {l : Loc} (at_ : G.In e l) : Kind l (G.wv e) := by
  obtain ⟨l',z,he⟩ := init
  obtain rfl : l' = l := by simpa [Exec.In,Exec.fp,he,eq_comm] using at_
  have eq := v.index.part.events.initial_value he
  rw [Exec.wv,he]
  change Kind l' z
  subst eq
  cases l' with
  | byte n p q =>
    intro _
    change (ℓ.init program _).obj = false
    unfold KLaunch.init Loc.init
    cases p with
    | none => dsimp only; split <;> [rfl; (split <;> rfl)]
    | some _ => rfl
  | heap k b =>
    intro _
    change (match (ℓ.allocs[k]?).bind (·.init b) with | some n => Val.num n.val | none => .leftover).obj = false
    split <;> rfl
  | hand => exact fun _ => rfl
  | bar => exact ⟨_,rfl,.inl rfl⟩
  | cell => trivial
  | wg => rfl
  | _ => exact ⟨_,rfl⟩

variable (w : Output.Whole v) (zero : Defined.Handle v)
include w zero

/-- The shape of an event's access. -/
theorem shape_of {x : Σ p, Op E p} (act : G.acc? e = some x) : Shape (⟨G.fp e,x.2⟩ : Access Loc E x.1) := by
  cases he : G.ev e with
  | init l' z => simp [Exec.acc?,he] at act
  | own t rec k y =>
    cases y with
    | acc y =>
      obtain ⟨i,m,r,st,rfl,pos,row,hs,hm⟩ := located_own v.index.atName he
      simp only [Exec.acc?,he,Option.some.injEq] at act
      subst act
      rw [Exec.fp,he]
      exact (Shape.mapR _).mpr ((shaped w zero row).1 _ (List.mem_of_getElem? hs) y (List.mem_of_getElem? hm))
    | _ => simp [Exec.acc?,he] at act
  | unit g y =>
    obtain ⟨t,n,q,j,r,y',_,row,there,_,eq⟩ := Prog.unit_name v.index.atName he
    obtain ⟨us,hu,hj⟩ := Option.bind_eq_some_iff.mp there
    simp only [Exec.acc?,he,Option.some.injEq] at act
    subst act
    rw [Exec.fp,he]
    have this : Shape (⟨y'.fp,y'.op.mapR (Name.unit t n q)⟩ : Access Loc (Name (Thread ℓ) Loc) .unit) := (Shape.mapR _).mpr ((shaped w zero row).2 _ (List.mem_of_getElem? hu) y' (List.mem_of_getElem? hj)).1
    rw [← eq] at this
    exact (Shape.mapR _).mp this

/-- A copy's source moves data, read in the copy's own unit. -/
theorem copy_of {g x : E} {fp : List Loc} (he : G.ev e = .unit g ⟨fp,.copy x⟩) : G.SameUnit x e ∧ ¬G.Writes x ∧ ∃ y, G.acc? x = some y ∧ plain y.2 = true := by
  obtain ⟨t,n,q,j,r,y',_,row,there,at_,eq⟩ := Prog.unit_name v.index.atName he
  obtain ⟨us,hu,hj⟩ := Option.bind_eq_some_iff.mp there
  obtain ⟨_,op⟩ := y'
  have op' : Op.copy (v.name x) = op.mapR (.unit t n q) := (Access.mk.inj eq).2
  cases op <;> try cases op'
  rename_i s
  have name : v.name x = .unit t n q s := Op.copy.inj op'
  obtain ⟨b,hb,ok,no⟩ := ((shaped w zero row).2 _ (List.mem_of_getElem? hu) _ (List.mem_of_getElem? hj)).2 s rfl
  obtain ⟨g',b',ev,at',same⟩ := Prog.unit_ev v.index.atName name row (by rw [hu]; exact hb)
  obtain rfl := v.index.inj (at'.trans at_.symm)
  refine ⟨⟨_,by rw [Exec.issueOf,ev],by rw [Exec.issueOf,he]⟩,?_,⟨_,b'.op⟩,by simp [Exec.acc?,ev],?_⟩
  · rw [← writes_mapR (Name.unit t n q),← (Access.mk.inj same).2,writes_mapR] at no
    simp [Exec.Writes,Exec.acc?,ev,no]
  rw [← plain_mapR b'.op v.name,(Access.mk.inj same).2,plain_mapR]
  exact ok

omit w zero in
/-- **Every arrival at a named barrier gives its form.** -/
theorem formed (v : View h runs G) {t : Thread ℓ} {rec : Thread ℓ × Nat} {st c' : Nat} {b : BarId} {fp : List Loc} {o : Strength (Rd × Wr)} {k : Nat × Option AluOp}
    {z n q : Nat} {bl : Option (Use .thread)} {y : Val} (he : G.ev e = .own t rec st (.acc ⟨fp,.rmw o (.bar k z n q) bl y⟩))
    (at_ : G.In e (.bar c' b)) : k = form b := by
  obtain ⟨i,m,r,st',_,pos,row,hs,hm⟩ := located_own v.index.atName he
  have mem : Loc.bar c' b ∈ fp := by rwa [Exec.In,Exec.fp,he] at at_
  have hit : Touch r (.bar c' b) true := .own (List.mem_of_getElem? hs) (List.mem_of_getElem? hm) mem rfl
  have live := (List.getElem?_eq_some_iff.mp row).1
  have valid : Valid (Prog.env (ℓ.prog program) t) ((v.run t).st i) r ((v.run t).st (i+1)) := by
    rcases (v.run t).step row with ok|⟨_,rfl,_⟩
    · exact ok
    cases hit <;> contradiction
  obtain ⟨home,g,x,n',f,_,_,_,_,_,site,which,_⟩ := Named.record Crews.forms valid hit
  obtain ⟨hx,_⟩ := Crews.operands v live.le site
  obtain rfl : b = Crews.name (Crews.six ((v.run t).st i).pc) := by
    simp only [TState.barId,hx,Option.bind_eq_bind,Option.bind_some] at which
    unfold Crews.number at which
    cases e : Crews.six ((v.run t).st i).pc <;> simp [Crews.name,e] at which ⊢ <;> exact which.symm
  subst home
  obtain ⟨_,_,_,mt,p,q',rfl,_⟩ := Crews.touched v row hit
  have mem' := List.mem_of_getElem? hm
  have stage := List.mem_of_getElem? hs
  have eq : (if Crews.six ((v.run t).st i).pc then 160 else 128) = if Crews.name (Crews.six ((v.run t).st i).pc) = Crews.name true then 160 else 128 := by
    cases Crews.six ((v.run t).st i).pc <;> rfl
  rcases List.mem_append.mp stage with hs|hs
  · simp only [syncEvs,meetEv,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> simp at mem'
  unfold barEvs at hs
  rcases List.mem_append.mp hs with hs|hs
  · cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp mem'
    exact Prod.ext eq rfl
  split at hs
  · cases List.mem_singleton.mp hs
    simp at mem'
  cases hs

end Lachesis.Gemm.Valid
