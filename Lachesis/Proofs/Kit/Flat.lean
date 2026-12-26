import Proofs.Kit.Rename
import Proofs.Kit.Gen

/-!
# The bytes themselves, whatever addresses name them

A host may map one memory at several addresses (`HostProgram.mapped`), so a program's location is a byte at one of them.
`HostProgram.byte` is the byte, and `Prog.flat` the program with every location so replaced. It is a program of one
launch by type: nothing in it says which launch waits for which, nor by which address a byte was named. Its runs are
the program's, renamed (`Rename.run`), and an execution of them is one of the program's (`Flat`): the same events read
and write the same bytes. What the program adds are the launches' orders, and the addresses' proxies.
-/

namespace Lachesis

variable {Th Cta Clu L R : Type} {host : HostProgram Clu L}

/-- The byte that a location names (`Ids.byte`), of a host alone. -/
def HostProgram.byte (h : HostProgram Clu L) (l : L) : L := h.mapped.elim l (· l |>.1)

/-- The program with every location the byte it names. -/
def Prog.flat (P : Prog Th Cta Clu L R host) : Prog Th Cta Clu L R where
  env t := (P.env t).map host.byte ((P.env t).pair.map fun p => ⟨fun l => (p.peer l).map host.byte, host.byte p.hand⟩)
  cta := P.cta
  clu := P.clu
  init := P.init
  space := P.space
  home := P.home
  answer := P.answer

variable [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [DecidableEq R]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L]

/-- The event with every location the byte it names. -/
def Event.flat {E : Type} : Event (ids Th Cta Clu L host) E → Event (ids Th Cta Clu L) E
  | .init l v => .init l v
  | .own t r k x => .own t r k (x.map host.byte)
  | .unit i a => .unit i (a.map host.byte)

/-- `G₀` is the execution `G` with every location the byte it names. -/
structure Flat {E : Type} (G : Exec (ids Th Cta Clu L host) E) (G₀ : Exec (ids Th Cta Clu L) E) : Prop where
  ev : ∀ e, (G.ev e).flat = G₀.ev e
  ro : G.ro = G₀.ro
  rf : G.rf = G₀.rf
  co : G.co = G₀.co
  sc : G.sc = G₀.sc
  cta : G.cta = G₀.cta
  clu : G.clu = G₀.clu
  space : G.space = G₀.space

namespace Flat

variable {E : Type} {G : Exec (ids Th Cta Clu L host) E} {G₀ : Exec (ids Th Cta Clu L) E} (h : Flat G G₀)
include h

theorem fp : G.fp = G₀.fp := by
  have own (x : Ev L) : (x.map host.byte).fp = x.fp.map host.byte := by cases x <;> rfl
  funext e
  unfold Exec.fp
  rw [← h.ev e]
  cases G.ev e <;> simp only [Event.flat, own, Access.map] <;> unfold HostProgram.byte <;> cases host.mapped <;> simp

theorem acc : G.acc? = G₀.acc? := by
  funext e
  unfold Exec.acc?
  rw [← h.ev e]
  cases G.ev e with
  | own _ _ _ x => cases x <;> rfl
  | _ => rfl

theorem issueOf : G.issueOf = G₀.issueOf := by
  funext e; unfold Exec.issueOf; rw [← h.ev e]; cases G.ev e <;> rfl

theorem asyncOp : G.asyncOp = G₀.asyncOp := by
  funext e; unfold Exec.asyncOp; rw [← h.ev e]
  cases G.ev e with
  | own _ _ _ x => cases x <;> rfl
  | _ => rfl

theorem own {e t r k} : (∃ x, G.ev e = .own t r k x) ↔ ∃ x, G₀.ev e = .own t r k x := by
  rw [← h.ev e]; cases G.ev e <;> simp [Event.flat]

theorem thOf : G.thOf = G₀.thOf := by
  funext e; unfold Exec.thOf; rw [← h.ev e]
  cases G.ev e with
  | unit i _ => simp only [Event.flat]; rw [← h.ev i]; cases G.ev i <;> rfl
  | _ => rfl

theorem isThread : G.IsThread = G₀.IsThread := by
  funext e; exact propext (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => h.own)

theorem isInit : G.IsInit = G₀.IsInit := by
  funext e; unfold Exec.IsInit; rw [← h.ev e]; cases G.ev e <;> simp [Event.flat]

theorem in_ : G.In = G₀.In := by unfold Exec.In; rw [h.fp]

theorem overlap : G.Overlap = G₀.Overlap := by unfold Exec.Overlap; rw [h.in_]

theorem reads : G.Reads = G₀.Reads := by unfold Exec.Reads; rw [h.acc]

theorem writes : G.Writes = G₀.Writes := by
  funext e; unfold Exec.Writes; rw [h.acc, ← h.ev e]; cases G.ev e <;> rfl

theorem rv : G.rv = G₀.rv := by unfold Exec.rv; rw [h.acc]

theorem wv : G.wv = G₀.wv := by
  funext e; unfold Exec.wv; rw [h.acc, h.rv, ← h.ev e]
  cases G.ev e <;> rcases G₀.acc? e with _ | ⟨_, op⟩ <;> first | rfl | (cases op <;> rfl)

theorem blocks : G.blocks = G₀.blocks := by unfold Exec.blocks; rw [h.acc]

theorem obj : G.obj = G₀.obj := by unfold Exec.obj; rw [h.acc]

theorem operand : G.operand? = G₀.operand? := by unfold Exec.operand?; rw [h.acc]

theorem maps (e : E) : G.proxy e = .tensormap ↔ G₀.proxy e = .tensormap := by
  unfold Exec.proxy; rw [← h.ev e]
  cases G.ev e with
  | unit i a =>
    show (if (a.op.operand? matches some (.map ..)) then _ else _) = _ ↔ (if (a.op.operand? matches some (.map ..)) then _ else _) = _
    split <;> [rfl; (split_ifs <;> simp)]
  | own _ _ _ x => cases x with
    | acc a => obtain ⟨_, op⟩ := a; cases op <;> rfl
    | _ => rfl
  | _ => rfl

theorem returns : G.Returns = G₀.Returns := by
  unfold Exec.Returns; rw [h.wv, h.fp, h.space]

theorem po : G.po = G₀.po := by
  funext a b; unfold Exec.po; rw [h.ro, ← h.ev a, ← h.ev b]
  cases G.ev a <;> cases G.ev b <;> simp [Event.flat]

theorem scFence : G.ScFence = G₀.ScFence := by
  funext e; unfold Exec.ScFence; rw [← h.ev e]
  cases G.ev e with
  | own _ _ _ x => cases x <;> simp [Event.flat, Ev.map]
  | _ => simp [Event.flat]

theorem dep : G.Dep = G₀.Dep := by
  unfold Exec.Dep Exec.SameUnit; rw [h.issueOf, h.writes, h.rf]

theorem commits (bulk : Bool) (n : Nat) : ∀ j b, G.CommitsBetween bulk j b n ↔ G₀.CommitsBetween bulk j b n := by
  have group : G.IsCommitGroup bulk = G₀.IsCommitGroup bulk := by
    funext e; unfold Exec.IsCommitGroup; rw [← h.ev e]
    cases G.ev e with
    | own _ _ _ x => cases x <;> simp [Event.flat, Ev.map]
    | _ => simp [Event.flat]
  induction n with
  | zero => intro j b; simp only [Exec.CommitsBetween, h.po]
  | succ n ih => intro j b; simp only [Exec.CommitsBetween, h.po, group, ih]

theorem completedBy : G.CompletedBy = G₀.CompletedBy := by
  have tracked (a j c b) : G.TrackedByArm a j c b ↔ G₀.TrackedByArm a j c b := by
    unfold Exec.TrackedByArm
    rw [← h.ev b]
    cases G.ev b with
    | init => rfl
    | unit i _ => simp only [Event.flat, h.po, h.asyncOp]
    | own _ _ _ x => cases x with
      | asyncWait d => cases d <;> simp only [Event.flat, Ev.map, h.po, h.commits, h.operand, h.maps]
      | _ => rfl
  funext a s
  unfold Exec.CompletedBy Exec.SameUnit Exec.Issued
  simp only [h.obj, h.issueOf, h.asyncOp, tracked]

theorem pipe : G.Pipe = G₀.Pipe := by
  unfold Exec.Pipe Exec.Issued; rw [h.issueOf, h.asyncOp, h.po, h.operand, h.overlap]

theorem waits : G.WaitsSatisfied ↔ G₀.WaitsSatisfied := by unfold Exec.WaitsSatisfied; rw [h.acc]

theorem invalid : G.Invalid ↔ G₀.Invalid := by
  have strong : G.strong = G₀.strong := by
    funext e
    unfold Exec.strong Exec.scope?
    rw [h.acc, ← h.ev e]
    cases G.ev e with
    | own _ _ _ x => cases x with
      | fence f => cases f <;> rfl
      | _ => rfl
    | _ => rfl
  unfold Exec.Invalid
  rw [h.acc, h.co, h.wv, h.reads, strong, h.in_, h.space]

/-! ### A ranked execution of the bytes, its launches in order

`Ranked.Ranked` is of one launch. A rank of the bytes' execution that also goes up along the launches' order (`grids`)
goes up along every order of the program's. -/

section Ranked

variable {rk : E → Nat} (seq : Ranked.Ranked G₀ rk) (grids : ∀ a w, G.AfterGrid a w → rk a < rk w)
  (starts : ∀ a w, G.LetsStart a w → rk a < rk w)
include seq

theorem up_dep {a b} (d : G.Dep a b) : rk a < rk b := seq.dep a b (h.dep ▸ d)

theorem up_po {a b} (p : G.po a b) : rk a < rk b := seq.po a b (h.po ▸ p)

theorem up_unit {u i} (p : G.issueOf u = some i) : rk i < rk u := seq.unit u i (h.issueOf ▸ p)

theorem up_obs {a b} (o : G.Obs a b) : rk a < rk b := by
  rcases o with o | ⟨o, -⟩ <;> exact Ranked.Ranked.trans_rank (fun a b e => h.up_dep seq (.inr e.1.1)) o

theorem up_sync {x y} (s : G.Sync x y) : rk x < rk y := by
  obtain ⟨hsc | ⟨w, r, ⟨-, rel⟩, o, ⟨-, -, acq⟩⟩, -⟩ := s
  · exact ((seq.sc _ _).1 (h.sc ▸ hsc)).2.2
  have lo : rk x ≤ rk w := by
    rcases rel with rfl | ⟨-, ⟨p, -⟩ | ⟨-, i, hi, -, p⟩⟩
    exacts [le_rfl, (h.up_po seq p).le, ((h.up_po seq p).trans (h.up_unit seq hi)).le]
  have hi : rk r ≤ rk y := by
    rcases acq with rfl | ⟨-, p, -⟩
    exacts [le_rfl, (h.up_po seq p).le]
  exact lo.trans_lt ((h.up_obs seq o).trans_le hi)

include grids starts

theorem up_carries {x u v} (c : G.Carries x u v) : rk u < rk v := by
  rcases c with p | ⟨s, -⟩ | ⟨⟨-, -, w, r, hw, o, -, p⟩, -⟩ | p | ⟨i, -⟩ | g
  · exact h.up_po seq p.1
  · exact h.up_sync seq s
  · have := (h.up_obs seq o).trans (h.up_po seq p)
    rcases hw with rfl | hw
    exacts [this, (h.up_po seq hw).trans this]
  · exact seq.pipe _ _ (h.pipe ▸ p)
  · exact h.up_unit seq i
  · exact g.elim (grids _ _ ·.1) (starts _ _)

theorem up_base {x y} (c : G.BaseCause x y) : x = y ∨ rk x < rk y := by
  obtain ⟨s, hs, hy⟩ := c
  have hy := (Relation.reflTransGen_iff_eq_or_transGen.1 hy).imp Eq.symm
    (Ranked.Ranked.trans_rank fun _ _ e => h.up_carries seq grids starts e)
  rcases hs with _ | hs
  · exact hy
  have : rk x < rk s := by
    rcases hs with r | ⟨-, c, hcs, w, ⟨⟨⟨l, hf⟩, -⟩, -⟩, t, r, k, k', a, b, hx, hw, hk⟩ | ⟨-, p⟩ | g
    · exact seq.rep _ _ (h.completedBy ▸ r)
    · exact ((h.up_po seq ⟨t, r, r, k, k', a, b, hx, hw, .inr ⟨rfl, hk⟩⟩).trans (h.up_dep seq (.inr ⟨l, hf⟩))).trans (h.up_po seq hcs)
    · exact h.up_po seq p
    · exact grids _ _ g
  rcases hy with rfl | hy
  exacts [.inr this, .inr (this.trans hy)]

theorem up_cause {x y} (c : G.Cause x y) : rk x < rk y := by
  have pp {x y} (p : G.ProxyPreserved x y) : rk x < rk y := (h.up_base seq grids starts p.reach).resolve_left p.1
  rcases c with p | ⟨z, o, p⟩ | ⟨-, w, g, a, -⟩ | ⟨-, -, i, hi, r⟩
  · exact pp p
  · exact (h.up_obs seq o).trans (pp p)
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 a with rfl | a
    exacts [grids _ _ g, (grids _ _ g).trans (Ranked.Ranked.trans_rank (fun _ _ e => h.up_carries seq grids starts e) a)]
  · rcases h.up_base seq grids starts r with rfl | r
    exacts [h.up_unit seq hi, r.trans (h.up_unit seq hi)]

/-- **A step-by-step run of the bytes is the program's**, admitted where it runs each launch after its prerequisites. -/
theorem admitted (ended : G.GridsEnded) : G.Admitted := by
  have com : G.Com = G₀.Com := by unfold Exec.Com; rw [h.rf, h.co, h.in_]
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩, h12, h13, -, -, -, h17, -⟩ := seq.admitted
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x c => ?_, h.waits.mpr h13, ended,
    fun a b hc c => lt_asymm (seq.com (com ▸ hc)) (h.up_cause seq grids starts c), fun x c => ?_, ?_, ?_⟩
  · rwa [h.rf, h.writes, h.reads, h.in_]
  · rwa [h.rf, h.reads, h.in_]
  · rwa [h.rf]
  · rwa [h.rf, h.reads, h.returns, h.fp, h.rv]
  · rwa [h.co, h.writes, h.overlap]
  · rwa [h.co]
  · rwa [h.co, h.overlap]
  · rwa [h.co, h.writes, h.overlap]
  · rwa [h.co, h.isInit, h.writes, h.overlap]
  · rwa [h.sc, h.scFence]
  · rw [h.sc, h.scFence]
    exact fun a b ha hb _ ne => (lt_or_gt_of_ne (seq.sc_ne a b ha hb ne)).imp (fun l => (seq.sc _ _).2 ⟨ha, hb, l⟩)
      fun l => (seq.sc _ _).2 ⟨hb, ha, l⟩
  · refine lt_irrefl _ (Ranked.Ranked.trans_rank (fun a b s => s.elim (fun e => ?_) (h.up_dep seq)) c)
    rcases e with ⟨-, p, -⟩ | u | ⟨r, -⟩ | g
    · exact h.up_po seq p
    · exact h.up_unit seq u
    · exact seq.rep _ _ (h.completedBy ▸ r)
    · exact grids _ _ g
  · exact lt_irrefl _ (Ranked.Ranked.trans_rank (fun u _ e => h.up_carries seq grids starts (e u)) c)
  · unfold Exec.RmwAfterSource; rwa [h.rf, h.writes, h.co]
  · exact fun S _ x c => lt_irrefl _ (Ranked.Ranked.trans_rank (rk := fun v : S => rk v)
      (fun a b e => e.elim (h.up_po seq) fun c => seq.com (com ▸ c)) c)

end Ranked

theorem waitsAt (D : E → Prop) : G.WaitsAt D = G₀.WaitsAt D := by
  funext b; unfold Exec.WaitsAt; rw [h.blocks, h.po]

theorem blocked {D : E → Prop} {H : Exec (ids Th Cta Clu L host) {e // D e}} {H₀ : Exec (ids Th Cta Clu L) {e // D e}}
    (hH : Flat H H₀) (b : E) : G.Blocked D H b ↔ G₀.Blocked D H₀ b := by
  unfold Exec.Blocked
  rw [h.in_, h.fp, h.acc, hH.writes, hH.in_, hH.co, hH.returns]

end Flat

/-- An event whose bytes' names agree with a renamed one's is that one, renamed. -/
theorem Event.unflat {E E' : Type} {f : E → E'} {x : Event (ids Th Cta Clu L) E} {y : Event (ids Th Cta Clu L host) E'}
    (h : x.mapE f = y.flat) : ∃ z : Event (ids Th Cta Clu L host) E, z.mapE f = y ∧ z.flat = x := by
  cases x with
  | init l v => cases y <;> cases h; exact ⟨.init l v, rfl, rfl⟩
  | own t r k x => cases y with
    | own t' r' k' x' => cases h; exact ⟨.own t r k x', rfl, rfl⟩
    | _ => cases h
  | unit i a => cases y with
    | unit i' a' =>
      obtain ⟨fp', op'⟩ := a'
      obtain ⟨fp, op⟩ := a
      simp only [Event.mapE, Event.flat, Access.map, Event.unit.injEq, Access.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨.unit i ⟨fp', op⟩, rfl, rfl⟩
    | _ => cases h

/-- An execution of the bytes, read as one of the program's by naming each event's bytes as `ev` does. -/
theorem Flat.exists {E : Type} (G₀ : Exec (ids Th Cta Clu L) E) {ev : E → Event (ids Th Cta Clu L host) E}
    (h : ∀ e, (ev e).flat = G₀.ev e) : Flat (host := host) { G₀ with ev } G₀ :=
  ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {P : Prog Th Cta Clu L R host} {rs : Th → List (StepOut L)}

/-- The records with every location the byte it names. -/
abbrev flatten (host : HostProgram Clu L) (rs : Th → List (StepOut L)) (t : Th) : List (StepOut L) :=
  (rs t).map (StepOut.map host.byte)

theorem ownAt_flat (t i k j) : ownAt (flatten host rs) t i k j = (ownAt rs t i k j).map (Ev.map host.byte) := by
  simp only [ownAt, List.getElem?_map]
  cases (rs t)[i]? with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Option.bind_some, StepOut.map, List.getElem?_map]
    cases r.own[k]? with
    | none => rfl
    | some row => simp

theorem evAt_flat (n : Name Th L) : P.flat.evAt (flatten host rs) n = (P.evAt rs n).map Event.flat := by
  cases n with
  | init l => rfl
  | own t i k j => simp only [Prog.evAt, ownAt_flat, Option.map_map]; rfl
  | unit t i u j =>
    simp only [Prog.evAt, List.getElem?_map]
    cases (rs t)[i]? with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some, StepOut.map, List.getElem?_map]
      cases r.unit[u]? with
      | none => rfl
      | some row => simp only [Option.map_some, Option.bind_some, List.getElem?_map, Option.map_map]; rfl

/-- **An execution of the bytes is the program's**, its events' bytes named as the records name them. -/
theorem Prog.Executes.unflat {E : Type} {G₀ : Exec (ids Th Cta Clu L) E} (hx : P.flat.Executes (flatten host rs) G₀) :
    ∃ G, P.Executes rs G ∧ Flat G G₀ ∧ G.answer = P.answer := by
  obtain ⟨name, inj, cov, hev, hro, hcta, hclu, hsp, hhome, hans⟩ := hx
  have named : ∀ e, ∃ y : Event (ids Th Cta Clu L host) E, P.evAt rs (name e) = some (y.mapE name) ∧ y.flat = G₀.ev e := by
    intro e
    have h := hev e
    rw [evAt_flat] at h
    obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨z, hz, hf⟩ := Event.unflat eq.symm
    exact ⟨z, hz ▸ hx, hf⟩
  choose ev hname hflat using named
  refine ⟨{ G₀ with ev }, ⟨name, inj, fun n hn => cov n ?_, hname, hro, hcta, hclu, hsp, hhome, hans⟩,
    Flat.exists G₀ hflat, hans⟩
  rwa [evAt_flat, Option.isSome_map]

/-- The events done of a renamed execution, likewise. -/
theorem Flat.restrict {E : Type} {G : Exec (ids Th Cta Clu L host) E} {G₀ : Exec (ids Th Cta Clu L) E} (h : Flat G G₀)
    (home : G.home = G₀.home) (answer : G.answer = G₀.answer) {D : E → Prop} {H₀ : Exec (ids Th Cta Clu L) {e // D e}}
    (hr : G₀.RestrictsTo D H₀) : ∃ H, G.RestrictsTo D H ∧ Flat H H₀ := by
  obtain ⟨hev, hro, hcta, hclu, hsp, hhome, hans⟩ := hr
  choose ev hname hflat using fun x => Event.unflat ((hev x).trans (h.ev x.1).symm)
  exact ⟨{ H₀ with ev }, ⟨hname, hro.trans h.ro.symm, hcta.trans h.cta.symm, hclu.trans h.clu.symm, hsp.trans h.space.symm,
    hhome.trans home.symm, hans.trans answer.symm⟩, Flat.exists H₀ hflat⟩

/-- `P`'s pairs are renamed with its bytes: the peer of a location is the peer of its byte. -/
def Prog.PeersFlat (P : Prog Th Cta Clu L R host) : Prop :=
  ∀ t p, (P.env t).pair = some p → ∀ l, (p.peer (host.byte l)).map host.byte = (p.peer l).map host.byte

theorem Prog.PeersFlat.renames (h : P.PeersFlat) (t : Th) :
    Pair.Renames host.byte (P.env t).pair ((P.env t).pair.map fun p => ⟨fun l => (p.peer l).map host.byte, host.byte p.hand⟩) := by
  cases hp : (P.env t).pair with
  | none => trivial
  | some p => exact ⟨rfl, h t p hp⟩

/-- **The bytes' runs are the program's**, renamed. -/
theorem Prog.PeersFlat.run (h : P.PeersFlat) {t : Th} {s s' : TState R} {rs' : List (StepOut L)} :
    Run (P.flat.env t) s rs' s' ↔ ∃ rs, Run (P.env t) s rs s' ∧ rs' = rs.map (StepOut.map host.byte) :=
  Rename.run (h.renames t)

#print axioms Prog.PeersFlat.run
#print axioms Prog.Executes.unflat

end Lachesis
