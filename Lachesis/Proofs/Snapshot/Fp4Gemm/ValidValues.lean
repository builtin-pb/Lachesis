import Proofs.Snapshot.Fp4Gemm.ValidAlloc

/-! # What each location holds

Every write leaves at a location a value of the location's kind (`Holds`): a count, a named barrier's state of the barrier's one
form, an allocator's units, data at every byte outside the mbarriers. A cell holds a state only before its grant and after its
free. So an access of data reads data, and a step of a word finds the state it needs.

That a cell's uses lie between its grant and its free is the hypothesis `Tenure`. -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {e f g w : E} {u a b : Nat} {l : Loc}

/-- An access that moves data at a location; a grant's update of its cells; a free's. -/
def Uses (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (e : E) (l : Loc) : Prop := G.In e l ∧ ∃ x, G.acc? e = some x ∧ moves x.2 = true
def Updates (up : Upd) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (g : E) : Prop := ∃ t q k cs y, G.ev g = .own t q k (.acc ⟨cs,.rmw .weak up none y⟩)
abbrev Grants (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (g : E) : Prop := Updates (.alloc 0 16) G g
abbrev Frees (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (f : E) : Prop := Updates (.dealloc 0 16) G f

/-- **Hypothesis: every multiply, copy of factors and load of a cell comes after a grant of the cell, and before any free of it.** -/
structure Tenure (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  granted : ∀ {e u a b}, Uses G e (.cell u a b) → ∃ g, Grants G g ∧ G.In g (.cell u a b) ∧ G.Cause g e
  freed : ∀ {e f u a b}, Uses G e (.cell u a b) → Frees G f → G.In f (.cell u a b) → G.Cause e f

/-! ## Grants and frees -/

theorem Updates.facts {up : Upd} (h : Updates up G g) : G.Reads g ∧ G.Writes g ∧ ¬G.IsInit g ∧ ¬G.IsNc g ∧
    ∃ x, G.acc? g = some ⟨.thread,.rmw .weak up none x⟩ ∧ G.rv g = x ∧ G.wv g = (up.eval x).getD x := by
  obtain ⟨_,_,_,_,x,ev⟩ := h
  have ⟨a,b,c,d,e⟩ := Exec.update_own ev; exact ⟨a,b,c,d,x,(Exec.own_facts ev).1,e⟩

section
variable (total : Total (ℓ.prog program) runs v.name)
include total

/-- What reaches a cell reaches cells alone: a use, a grant or a free. -/
theorem at_cell (T : Tale v (fun t => (runs t).length) wins) {x : Σ p, Op E p} (act : G.acc? e = some x) (at_ : G.In e (.cell u a b)) :
    (∀ l, G.In e l → Cell l) ∧ (moves x.2 = true ∨
      (∃ t m r y cs, Did T t grantSpot m r ∧ t.2.val = 0 ∧ rank t = 0 ∧ pair t = u / 2 ∧ v.name e = .own t m 4 0 ∧
        G.ev e = .own t (t,m) 4 (.acc ⟨cs,.rmw .weak (.alloc 0 16) none y⟩)) ∨
      ∃ t m r y cs, Did T t (freeSpot t) m r ∧ t.2.val = 0 ∧ t.1.val = u ∧ v.name e = .own t m 2 1 ∧
        G.ev e = .own t (t,m) 2 (.acc ⟨cs,.rmw .weak (.dealloc 0 16) none y⟩)) := by
  cases seen T total act with
  | @own t p m k j r a D name ev A =>
    have fp := (Exec.own_facts ev).2.1
    rw [Exec.In,fp] at at_
    obtain ⟨cells,what,_⟩ := A.at_ at_
    refine ⟨fun l hl => cells l (by rwa [Exec.In,fp] at hl),?_⟩
    obtain ⟨_,_⟩ := a
    rcases what with ⟨zero,line,even,home,rfl,rfl,x,rfl⟩ | ⟨zero,line,home,rfl,rfl,x,rfl⟩
    · obtain rfl := D.at_line.1 line
      exact .inr (.inl ⟨t,m,r,_,_,D,zero,even,home.symm,name,ev⟩)
    · obtain rfl := D.at_line.2.2 line
      exact .inr (.inr ⟨t,m,r,_,_,D,zero,home,name,ev⟩)
  | @unit p g y ev W =>
    rw [Exec.In,Exec.fp,ev] at at_
    cases W with
    | moved h =>
      refine ⟨fun l hl => (h.2.resolve_left (fun s => s.1 _ at_)).1 l (by rwa [Exec.In,Exec.fp,ev] at hl),.inl ?_⟩
      rw [Exec.acc?,ev] at act; cases act; exact h.1
    | pay _ fp _ => obtain ⟨_,_,e,_⟩ := fp.octet at_; cases e

theorem grant_at (T : Tale v (fun t => (runs t).length) wins) (h : Grants G g) (at_ : G.In g (.cell u a b)) :
    ∃ t m r y cs, Did T t grantSpot m r ∧ t.2.val = 0 ∧ rank t = 0 ∧ pair t = u / 2 ∧ v.name g = .own t m 4 0 ∧
      G.ev g = .own t (t,m) 4 (.acc ⟨cs,.rmw .weak (.alloc 0 16) none y⟩) := by
  obtain ⟨_,_,_,_,x,act,_⟩ := h.facts
  rcases (at_cell total T act at_).2 with m | h' | ⟨_,_,_,_,_,_,_,_,_,ev⟩
  · cases m
  · exact h'
  · cases act.symm.trans (Exec.own_facts ev).1

theorem free_at (T : Tale v (fun t => (runs t).length) wins) (h : Frees G f) (at_ : G.In f (.cell u a b)) :
    ∃ t m r y cs, Did T t (freeSpot t) m r ∧ t.2.val = 0 ∧ t.1.val = u ∧ v.name f = .own t m 2 1 ∧
      G.ev f = .own t (t,m) 2 (.acc ⟨cs,.rmw .weak (.dealloc 0 16) none y⟩) := by
  obtain ⟨_,_,_,_,x,act,_⟩ := h.facts
  rcases (at_cell total T act at_).2 with m | ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ | h'
  · cases m
  · cases act.symm.trans (Exec.own_facts ev).1
  · exact h'

/-- A cell is granted once and freed once. -/
theorem grant_once (T : Tale v (fun t => (runs t).length) wins) (hg : Grants G g) (hf : Grants G f) (at_ : G.In g (.cell u a b)) (at' : G.In f (.cell u a b)) : g = f := by
  obtain ⟨t,m,r,_,_,D,z,q,p,name,_⟩ := grant_at total T hg at_
  obtain ⟨t',m',r',_,_,D',z',q',p',name',_⟩ := grant_at total T hf at'
  obtain rfl := same_thread (p.trans p'.symm) (q.trans q'.symm) z z'
  obtain ⟨rfl,_⟩ := D.same D'
  exact v.index.inj (name.trans name'.symm)

theorem free_once (T : Tale v (fun t => (runs t).length) wins) (hg : Frees G g) (hf : Frees G f) (at_ : G.In g (.cell u a b)) (at' : G.In f (.cell u a b)) : g = f := by
  obtain ⟨t,m,r,_,_,D,z,p,name,_⟩ := free_at total T hg at_
  obtain ⟨t',m',r',_,_,D',z',p',name',_⟩ := free_at total T hf at'
  obtain rfl : t = t' := Prod.ext (Fin.ext (p.trans p'.symm)) (Fin.ext (z.trans z'.symm))
  obtain ⟨rfl,_⟩ := D.same D'
  exact v.index.inj (name.trans name'.symm)

/-- **A free follows the grant**: the lane that frees has taken part in it. -/
theorem grant_free (T : Tale v (fun t => (runs t).length) wins) (hf : Frees G f) (at_ : G.In f (.cell u a b)) :
    ∃ g, Grants G g ∧ G.In g (.cell u a b) ∧ G.Cause g f := by
  obtain ⟨t,m,r,_,cs,D,z,home,_,evf⟩ := free_at total T hf at_
  obtain ⟨s,n,q,S,zs,rs,ps,carry⟩ := granter total D z (spots_rise t (n := 0) (m := 2) (by decide) (by decide))
  obtain ⟨_,_,y,cs',_,_,rec⟩ := even_record S total zs rs
  obtain ⟨g,name,ev⟩ := S.own ⟨total,matched T⟩ (j := 0) (by rw [rec]; rfl)
  have K := (kinds_of total S).own (k := 4) (j := 0) (a := ⟨cs',.rmw .weak (.alloc 0 16) none y⟩) (by rw [rec]; rfl)
  have K' := (kinds_of total D).own (k := 2) (j := 1) (a := ⟨cs,.rmw .weak (.dealloc 0 16) none _⟩) (by
    obtain ⟨x,hx,ev'⟩ := D.ev ‹v.name f = _›
    rw [evf] at ev'; injection ev' with _ _ _ e; rw [hx,← e])
  have small : a < 128 ∧ b < 512 := (K'.at_ (l := .cell u a b) (by rwa [Exec.In,Exec.fp,evf] at at_)).2.2
  have inG : G.In g (.cell u a b) := by
    rw [Exec.In,Exec.fp,ev]
    cases K with
    | grant _ _ _ _ fp =>
      have pt : pair t = t.1.val / 2 := rfl
      exact (fp _).mpr ⟨u,a,b,rfl,by omega,small⟩
    | _ => simp_all [moves]
  refine ⟨g,⟨_,_,_,_,_,ev⟩,inG,carried_cause ev evf (carry ev (by decide) evf) ?_⟩
  rintro rfl; cases (Exec.own_facts ev).1.symm.trans (Exec.own_facts evf).1

/-- The source of a grant's read is the launch. -/
theorem grant_source (tn : Tenure G) (T : Tale v (fun t => (runs t).length) wins) (hg : Grants G g) (rf : G.rf w (.cell u a b) g) : G.IsInit w := by
  obtain ⟨rd,wr,_,nc,_⟩ := hg.facts
  obtain ⟨ww,_,aw,at_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  by_contra ni
  obtain ⟨x,act⟩ := Exec.access_of (.inr ww) ni
  have late {g'} (h : Grants G g') (inG : G.In g' (.cell u a b)) (c : G.Cause g' w) : False := by
    obtain rfl := grant_once total T h hg inG at_
    exact v.admitted.not_cause_rf rf nc c
  rcases (at_cell total T act aw).2 with m | ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ | ⟨_,_,_,_,_,_,_,_,_,ev⟩
  · obtain ⟨g',h,inG,c⟩ := tn.granted ⟨aw,x,act,m⟩
    exact late h inG c
  · obtain rfl := grant_once total T ⟨_,_,_,_,_,ev⟩ hg aw at_
    exact v.admitted.rf_self rf ni
  · obtain ⟨g',h,inG,c⟩ := grant_free total T ⟨_,_,_,_,_,ev⟩ aw
    exact late h inG c

/-- A grant finds its cells unheld and leaves leftover contents. -/
theorem grant_value (tn : Tenure G) (T : Tale v (fun t => (runs t).length) wins) (hg : Grants G g) (at_ : G.In g (.cell u a b)) : G.rv g = .unheld ∧ G.wv g = .leftover := by
  obtain ⟨rd,wr,ni,nc,x,act,rv,wv⟩ := hg.facts
  have cells := (at_cell total T act at_).1
  have fresh {w : E} {l : Loc} (rf : G.rf w l g) : G.wv w = .unheld := by
    obtain ⟨_,_,aw,at'⟩ := v.admitted.wf.rf_wf _ _ _ rf
    obtain ⟨_,_,_,rfl⟩ := cells _ at'
    exact (init_value v (grant_source total tn T hg rf) aw).2
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total g _ rd at_
  obtain ⟨w',l',rf',same⟩ := (v.admitted.wf.rv_wf g rd).object_source ((v.admitted.wf.rv_wf g rd).obj_of rf (by rw [fresh rf]; rfl))
  have read : G.rv g = .unheld := by rw [← same,fresh rf']
  refine ⟨read,?_⟩
  rw [wv,← rv,read]; rfl

/-- **A state that a cell holds beside a use of the cell, or its free, is out of its reach**: it is the free's, after the use, or the launch's,
which the grant overwrote before. -/
theorem stale (tn : Tenure G) (T : Tale v (fun t => (runs t).length) wins) (use : Uses G e (.cell u a b) ∨ Frees G e) (at_ : G.In e (.cell u a b)) (aw : G.In w (.cell u a b))
    (held : G.IsInit w ∨ Frees G w) (ne : w ≠ e) : G.Cause e w ∨ G.IsInit w ∧ ∃ g, Grants G g ∧ G.In g (.cell u a b) ∧ g ≠ e ∧ G.Cause g e := by
  rcases held with init | free
  · obtain ⟨g,hg,inG,c⟩ : ∃ g, Grants G g ∧ G.In g (.cell u a b) ∧ G.Cause g e := use.elim tn.granted fun f => grant_free total T f at_
    refine .inr ⟨init,g,hg,inG,?_,c⟩
    rintro rfl
    obtain ⟨_,_,_,_,_,act,_⟩ := hg.facts
    rcases use with ⟨_,_,act',m⟩ | free
    · cases act.symm.trans act'; cases m
    · obtain ⟨_,_,_,_,_,act',_⟩ := free.facts; cases act.symm.trans act'
  · exact .inl (use.elim (fun use => tn.freed use free aw) fun f => (ne (free_once total T free f aw at_)).elim)

/-- So its read finds none. -/
theorem unread (tn : Tenure G) (T : Tale v (fun t => (runs t).length) wins) (use : Uses G e (.cell u a b) ∨ Frees G e) (rf : G.rf w (.cell u a b) e) (real : ¬G.IsInit e) (nc : ¬G.IsNc e) :
    ¬(G.IsInit w ∨ Frees G w) := fun held => by
  obtain ⟨_,_,aw,at_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  rcases stale total tn T use at_ aw held (by rintro rfl; exact v.admitted.rf_self rf real) with c | ⟨init,g,hg,inG,ne,c⟩
  · exact v.admitted.not_cause_rf rf nc c
  · exact v.admitted.no_read_init rf nc init hg.facts.2.1 inG hg.facts.2.2.1 ne c
end

/-! ## The values of a location -/

/-- What a write `e` may leave at a location. -/
def Holds (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (e : E) : Loc → Prop
  | .meet .. | .cround .. => ∃ n, G.wv e = .arrived n
  | .bar _ b => ∃ s, G.wv e = .bar s ∧ (s.arrived = 0 ∨ s.form = form b)
  | .cell .. => (G.wv e).obj = true → G.IsInit e ∨ Frees G e
  | .byte _ (some (_,none)) o => ¬gauge o → (G.wv e).obj = false
  | .byte _ none _ | .heap .. | .hand _ => (G.wv e).obj = false
  | _ => True

theorem Holds.soft (h : Holds G e l) (s : Soft l) : (G.wv e).obj = false := by
  rcases l with ⟨_,_ | ⟨_,_ | _⟩,_⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact h | exact h s | exact s.elim

theorem Holds.of_data (s : Soft l ∨ Cell l) (h : (G.wv e).obj = false) : Holds G e l := by
  rcases s with s | ⟨_,_,_,rfl⟩
  · rcases l with ⟨_,_ | ⟨_,_ | _⟩,_⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact h | exact fun _ => h | exact s.elim
  · intro o; rw [h] at o; cases o

theorem init_holds (v : View ℓ runs G) (init : G.IsInit e) (at_ : G.In e l) : Holds G e l := by
  have eq := (init_value v init at_).2
  cases l with
  | byte n p o =>
    have data : (G.wv e).obj = false := by
      rw [eq]
      change (ℓ.init program _).obj = false
      unfold KLaunch.init Loc.init
      cases p with
      | none => dsimp only; split <;> [rfl; (split <;> rfl)]
      | some _ => rfl
    rcases p with _ | ⟨_,_ | _⟩
    · exact data
    · exact fun _ => data
    · trivial
  | heap k b =>
    change (G.wv e).obj = false
    rw [eq]
    change (match (ℓ.allocs[k]?).bind (·.init b) with | some n => Val.num n.val | none => .leftover).obj = false
    split <;> rfl
  | hand => change (G.wv e).obj = false; rw [eq]; rfl
  | bar => exact ⟨_,eq,.inl rfl⟩
  | cell => exact fun _ => .inl init
  | meet => exact ⟨_,eq⟩
  | cround => exact ⟨_,eq⟩
  | _ => trivial

section
variable (total : Total (ℓ.prog program) runs v.name)
include total

/-- A use, or a free, reads data where its sources left what they may. -/
theorem uses_data (tn : Tenure G) (T : Tale v (fun t => (runs t).length) wins) (rd : G.Reads e) (nc : ¬G.IsNc e)
    (kind : ∀ l, G.In e l → Soft l ∨ ∃ u a b, l = .cell u a b ∧ (Uses G e l ∨ Frees G e)) (sources : ∀ w l, G.rf w l e → Holds G w l) : (G.rv e).obj = false := by
  refine v.admitted.data rd fun w l rf => ?_
  rcases kind l (v.admitted.wf.rf_wf _ _ _ rf).2.2.2 with soft | ⟨u,a,b,rfl,use⟩
  · exact (sources w l rf).soft soft
  · by_contra obj
    exact unread total tn T use rf (Exec.Reads.not_init rd) nc (sources w _ rf (by simpa using obj))

omit total in
/-- An arrival at a count finds and leaves a count. -/
theorem count_step (v : View ℓ runs G) {t : Thread ℓ} {q : Thread ℓ × Nat} {k : Nat} {s : Strength (Rd × Wr)} {y : Val}
    (ev : G.ev e = .own t q k (.acc ⟨[l],.rmw s .rendezvousArrive none y⟩)) (sources : ∀ w, G.rf w l e → ∃ n, G.wv w = .arrived n) :
    (∃ n, G.wv e = .arrived n) ∧ (Upd.rendezvousArrive.eval y).isSome := by
  obtain ⟨rd,_,_,_,rv,wv⟩ := Exec.update_own ev
  obtain ⟨w,rf,_,_,same⟩ := v.admitted.word rd (l := l) (Exec.own_facts ev).2.1
  obtain ⟨n,hn⟩ := sources w rf
  obtain rfl : y = .arrived n := by rw [← rv,same (by rw [hn]; rfl),hn]
  exact ⟨⟨_,wv⟩,rfl⟩

omit total in
/-- An arrival at a named barrier finds and leaves its state, of the barrier's one form. -/
theorem bar_step (v : View ℓ runs G) {t : Thread ℓ} {q : Thread ℓ × Nat} {k n c : Nat} {s : Strength (Rd × Wr)} {y : Val} {b : BarId}
    (ev : G.ev e = .own t q k (.acc ⟨[l],.rmw s (.bar (form b) 0 n c) none y⟩)) (sources : ∀ w, G.rf w l e → ∃ s, G.wv w = .bar s ∧ (s.arrived = 0 ∨ s.form = form b)) :
    (∃ s, G.wv e = .bar s ∧ (s.arrived = 0 ∨ s.form = form b)) ∧ ((Upd.bar (form b) 0 n c).eval y).isSome := by
  obtain ⟨rd,_,_,_,rv,wv⟩ := Exec.update_own ev
  obtain ⟨w,rf,_,_,same⟩ := v.admitted.word rd (l := l) (Exec.own_facts ev).2.1
  obtain ⟨x,hx,ok⟩ := sources w rf
  obtain rfl : y = .bar x := by rw [← rv,same (by rw [hx]; rfl),hx]
  obtain ⟨x',eq,ok'⟩ : ∃ x', x.arrive (form b) 0 n c = some x' ∧ (x'.arrived = 0 ∨ x'.form = form b) := by
    unfold BarState.arrive
    rw [ite_eq_left ok]
    dsimp only
    split <;> [exact ⟨_,rfl,.inl rfl⟩; exact ⟨_,rfl,.inr rfl⟩]
  simp only [Upd.eval,eq,Option.map_some,Option.getD_some] at wv ⊢
  exact ⟨⟨x',wv,ok'⟩,rfl⟩

omit total in
theorem Word8.holds {fp : List Loc} (h : Word8 fp) (m : l ∈ fp) : Holds G e l := by
  obtain ⟨_,_,rfl,g⟩ := h.octet m
  exact fun no => (no g).elim

/-- **Every write leaves what its locations may hold, and every use reads data.** -/
theorem holds (tn : Tenure G) (T : Tale v (fun t => (runs t).length) wins) (e : E) : (G.Writes e → ∀ l, G.In e l → Holds G e l) ∧
    ∀ x, G.acc? e = some x → moves x.2 = true → G.Reads e → (G.rv e).obj = false := by
  refine v.admitted.along v.index.part.events.finite_noninitial (Q := fun e => (G.Writes e → ∀ l, G.In e l → Holds G e l) ∧
    ∀ x, G.acc? e = some x → moves x.2 = true → G.Reads e → (G.rv e).obj = false) (fun e ih => ?_) e
  have sources : ∀ w l, G.rf w l e → Holds G w l := fun w l rf => (ih w (.inr ⟨l,rf⟩)).1
    (v.admitted.wf.rf_wf _ _ _ rf).1 l (v.admitted.wf.rf_wf _ _ _ rf).2.2.1
  constructor
  · intro wr l at_
    by_cases ni : G.IsInit e
    · exact init_holds v ni at_
    obtain ⟨x,act⟩ := Exec.access_of (.inr wr) ni
    cases seen T total act with
    | @own t p m k j r a D name ev A =>
      obtain ⟨_,fp,wrs,_⟩ := Exec.own_facts ev
      have number (m : moves a.op = true) : (G.wv e).obj = false := by
        obtain ⟨_,op⟩ := a
        cases op with
        | write => simp [Exec.wv,Exec.acc?,ev,Op.mapR,Val.obj]
        | read => cases wrs.mp wr
        | _ => cases m
      have d := A.at_ (by rwa [Exec.In,fp] at at_)
      have wr := wrs.mp wr
      obtain ⟨_,op⟩ := a
      cases l with
      | byte _ q _ =>
        rcases q with _ | ⟨_,_ | _⟩
        · exact number d
        · exact fun no => d.elim (fun d => (no d.1).elim) fun d => number d.2.1
        · trivial
      | heap => exact number d
      | meet | cround =>
        obtain ⟨rfl,⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩⟩ := d
        · exact (count_step v ev (sources · _)).1
        · cases wr
      | bar =>
        obtain ⟨rfl,⟨_,_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩⟩ := d
        · exact (bar_step v ev (sources · _)).1
        · cases wr
      | cell =>
        obtain ⟨_,⟨_,_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩,_⟩ := d
        · intro obj; rw [(grant_value total tn T ⟨_,_,_,_,_,ev⟩ at_).2] at obj; cases obj
        · exact fun _ => .inr ⟨_,_,_,_,_,ev⟩
      | hand =>
        obtain ⟨_,_,⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩⟩ := d
        · cases wr
        · exact number rfl
      | alloc | wg => trivial
    | @unit p g a ev W =>
      have in_ : l ∈ a.fp := by rwa [Exec.In,Exec.fp,ev] at at_
      cases W with
      | pay _ w => exact w.holds in_
      | moved h =>
        refine .of_data (h.2.imp (fun s => s.1 l in_) fun c => c.1 l in_) ?_
        obtain ⟨_,op⟩ := a
        cases op with
        | write => simp [Exec.wv,Exec.acc?,ev,Val.obj]
        | read => simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
        | copy s =>
          rw [show G.wv e = G.rv s by simp [Exec.wv,Exec.acc?,ev]]
          obtain ⟨fp',y,hs⟩ := copy_source T total ev
          exact (ih s (.inl ⟨⟨_,by rw [Exec.issueOf,hs],by rw [Exec.issueOf,ev]⟩,by simp [Exec.Writes,Exec.acc?,hs,Op.writes],wr⟩)).2 _ (by rw [Exec.acc?,hs]) rfl (by rw [Exec.Reads,Exec.acc?,hs]; rfl)
        | _ => cases h.1
  · intro x act m rd
    have nc : ¬G.IsNc e := by rintro ⟨_,_,_,_,_,ev⟩; rw [Exec.acc?,ev] at act; cases act; cases m
    refine uses_data total tn T rd nc (fun l at_ => ?_) sources
    have use := fun {u a b} (e' : l = .cell u a b) => (⟨u,a,b,e',.inl ⟨at_,x,act,m⟩⟩ : ∃ u a b, l = .cell u a b ∧ (Uses G e l ∨ Frees G e))
    cases seen T total act with
    | @own t p m k j r a D name ev A =>
      have rd := (Exec.own_facts ev).2.2.2.1.mp rd
      rw [Exec.In,(Exec.own_facts ev).2.1] at at_
      cases (Exec.own_facts ev).1.symm.trans act
      rw [moves_mapR] at m
      cases A with
      | moved h => exact .inl (h.2 l at_)
      | pass _ _ _ _ _ o => rw [o] at rd; cases rd
      | fresh _ o | look _ o | take _ _ _ _ _ _ o | quit _ _ _ _ o | drop _ _ _ _ o | grant _ _ _ _ _ o | free _ _ _ _ o | pay _ _ _ o => rw [o] at m; cases m
      | count _ _ o => rcases o with ⟨_,_,o⟩ | ⟨_,_,_,o⟩ <;> rw [o] at m <;> cases m
      | bar _ o => rcases o with ⟨_,_,_,_,o⟩ | ⟨_,_,_,o⟩ <;> rw [o] at m <;> cases m
      | query _ o | peek _ o => rcases o with o | o <;> rw [o] at m <;> cases m
    | @unit p g a ev W =>
      rw [Exec.In,Exec.fp,ev] at at_
      rw [Exec.acc?,ev] at act; cases act
      cases W with
      | moved h => exact h.2.imp (fun s => s.1 l at_) fun c => have ⟨_,_,_,e⟩ := c.1 l at_; use e
      | pay _ _ o => rw [o] at m; cases m
end

end Lachesis.Fp4.Valid
