import Proofs.Kit.Barriers.Exchange.Words
import Proofs.Kit.Barriers.Trace.Publication
import Proofs.Kit.Barriers.Program.Cuts

/-!
# Every blocking phase observation is in the plan

Go from one touched byte to the particular thread and record, recover
the acquire stamp from the lane's projection, and use the address proof
to rule out every other block or word.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog Front

section

variable {Q E : Type} {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {j : Fin ℓ.nctas} {e : E} {l : Loc} {keep : LocalWord → Bool} {w : LocalWord}
  {win : Nat → Nat} {code : EventList} {mode : LocalWord → Mode} {T : List (Stamp LocalWord Nat)}

theorem Blocks.acquire (h : Blocks s d ℓ v finish)
    (placed : ∀ t, f.atWord t = LocalWord.fp v t.1)
    (hf : f.Valid runs name G)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (inside : CutReads G f.limit)
    (kept : keep w) (hit : G.In e l) (byte : l ∈ LocalWord.fp v j w)
    {t r k fp sc cond y}
    (ev : G.ev e = .own t r k (.acc ⟨fp,.read sc (.wait cond) y⟩)) (test : phaseTest cond) :
    let marks t := (f.marks t).filter (selected keep ∘ Prod.snd)
    let chart := f.chart marks name (h.thread j) win
    chart.Reads s.crew code runs G → s.crew.Indexed win code mode T →
    ((chart.layout s.crew code G).plan mode T).Wait w e := by
  intro marks chart reads idx
  obtain ⟨n,u,rfl,_,hs⟩ := Prog.own_name hn ev
  obtain ⟨row,hr,op⟩ := Option.bind_eq_some_iff.mp hs
  have lt : n < f.limit t := inside ev (by
    cases cond <;> simp [phaseTest,Exec.obj,Exec.acc?,ev,Op.mapR,Op.obj,Cond.obj] at test ⊢)
  have emitted := hf.emits _ _ _ hr lt
  obtain ⟨hk,hfp,ha,x,p,hw⟩ := emitted.waits op test
  have mem : (n,.wait x p) ∈ f.marks t := Report.mem.mpr ⟨lt,List.mem_filter.mpr ⟨hw,rfl⟩⟩
  have place := hfp.trans (emitted.reads _ _ hw).byte
  rw [placed] at place
  simp only [Exec.In,Exec.fp,ev,Ev.fp,place] at hit
  obtain ⟨j',a,i,role,hi,rfl⟩ := h.cover t
  obtain ⟨eq,rfl⟩ := LocalWord.apart hit byte
  obtain rfl := Fin.ext (a := j') (b := j) eq
  rw [hk,hfp,ha] at ev
  exact Chart.returned reads idx role hi (List.mem_filter.mpr ⟨mem,kept⟩) ev

theorem named_read (unpaired : d.paired = false) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G)
    (hr : (ℓ.prog d).Runs runs) {c : Nat} {id : BarId}
    (read : G.Reads e) (ro : ¬G.Writes e) (hit : G.In e (.bar c id)) :
    ∃ t r k fp sc m y, G.ev e = .own t r k (.acc ⟨fp,.read sc (.wait (.past m)) y⟩) := by
  have ni : ¬G.IsInit e := by rintro ⟨_,_,ev⟩; simp [Exec.Reads,Exec.acc?,ev] at read
  obtain ⟨t,r,k,x,ev⟩ := (B.named hr unpaired ni (.inl read) hit).2.2.2.1
  obtain ⟨name,_,_,hn,_⟩ := B.events
  obtain ⟨_,_,_,_,hs⟩ := Prog.own_name hn ev
  obtain ⟨row,hy,hx⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨_,_,hv⟩ := Warp.valid_at (hr.1 t).choose_spec hy
  cases x with
  | acc x =>
    have inX : Loc.bar c id ∈ x.fp := by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hit
    obtain ⟨_,_,_,hop⟩ := (Warp.named_record unpaired hv).1 hx inX
    rcases hop with ⟨_,_,_,_,_,eq⟩ | ⟨p,y,eq⟩
    · simp [Exec.Writes,Exec.acc?,ev,eq,Op.mapR,Op.writes] at ro
    obtain ⟨fp,o⟩ := x
    change o = _ at eq
    subst o
    exact ⟨_,_,_,_,_,_,_,ev⟩
  | _ => simp [Exec.Reads,Exec.acc?,ev] at read

end

/-!
## Memory safety of a named word

A read-only access at the address of a named barrier must be the
acquire of a sync. All contributing writes are in the same chart.
There are no location or lifetime premises on the user.
-/

section

variable {Q E : Type} {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {j : Fin ℓ.nctas} {e : E} {keep : LocalWord → Bool} {id : BarId}
  {win : Nat → Nat} {code : EventList} {mode : LocalWord → Mode} {T : List (Stamp LocalWord Nat)}
  {p : Fin ℓ.nctas → Plan LocalWord E} {done : Prop}

theorem Blocks.named_protected (h : Blocks s d ℓ v finish)
    (hr : (ℓ.prog d).Runs runs) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (placed : ∀ t, f.atWord t = LocalWord.fp v t.1)
    (hf : f.Valid runs name G)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (inside : CutReads G f.limit)
    (loc : Located p G (fun j => LocalWord.fp v j) keep)
    (kept : keep (.bar id.val)) (ni : ¬G.IsInit e) (mem : G.IsMemOp e) (hit : G.In e (.bar j id)) :
    let marks t := (f.marks t).filter (selected keep ∘ Prod.snd)
    let chart := f.chart marks name (h.thread j) win
    chart.Reads s.crew code runs G → s.crew.Indexed win code mode T →
    p j = (chart.layout s.crew code G).plan mode T →
    (p j).Rules G → G.Protected (.bar j id) done := by
  intro marks chart reads idx eq rules
  have byte : .bar j id ∈ LocalWord.fp v j (.bar id.val) := by simp [LocalWord.fp,id.isLt]
  have post {a} (hi : ¬G.IsInit a) (hw : G.Writes a) (hl : G.In a (.bar j id)) :
      (p j).Arr (.bar id.val) a := by
    obtain ⟨_,updated,contrib⟩ := (B.named hr h.unpaired hi (.inr hw) hl).2.2.2.2 hw
    exact loc.places updated contrib kept hl byte
  have observed {a} (rd : G.Reads a) (ro : ¬G.Writes a) (hl : G.In a (.bar j id)) :
      (p j).Wait (.bar id.val) a := by
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := named_read h.unpaired B hr rd ro hl
    rw [eq]
    exact h.acquire placed hf hn inside kept hl byte ev trivial reads idx
  have active : (p j).Arr (.bar id.val) e ∨ (p j).Wait (.bar id.val) e := by
    by_cases hw : G.Writes e
    · exact .inl (post ni hw hit)
    exact .inr (observed (mem.resolve_right hw) hw hit)
  obtain ⟨z,word⟩ := rules.word _ ⟨_,active⟩
  have hz : G.In z (.bar j id) := by
    rcases active with arr | wait
    · exact (word.arr _ arr _).mp hit
    exact (word.wait _ wait _).mp hit
  have initial : G.IsInit z := by
    by_contra hn
    exact word.fresh (rules.modifies (post hn word.writes hz)).choose_spec.reads
  obtain ⟨_,_,he⟩ := initial
  have atZ := hz
  simp [Exec.In,Exec.fp,he] at atZ
  subst_vars
  apply word.protect rules ha hz
  · rintro a ⟨_,_,ev⟩ inA diff
    simp [Exec.In,Exec.fp,ev] at inA
    subst_vars
    exact (diff (B.events.init_unique ev he)).elim
  · simp [Exec.acc?,he]
  · exact fun rd ro hl => .inl (observed rd ro hl)
  · rw [B.events.space]
    exact fun h => nomatch h
  · rintro _ a ⟨_,_,space,_⟩
    rw [B.events.space] at space
    cases space <;> contradiction

end

/-!
## Memory safety on a selected set of barrier words

Use exactly the plan already checked against the events. Initialized
but unused bytes, first probes of waits and ordinary live words all
use the same proof. The incoming separation condition excludes alias
with payload data. It says nothing about order or definedness.
-/

section

variable {Q R E : Type} [DecidableEq R] {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q} {a : Schedule R LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {entry : BarId} {m : Nat} {offsets : List Nat} {use : LocalWord → Bool}
  {h : Blocks s d ℓ v finish}
  {win : Nat → Nat → Fin 32}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {tr : Fin ℓ.nctas → Script a}

theorem Chart.Source.origin {t n e} (B : Exec.Protocol.Prefix (ℓ.prog d) runs G)
    (s : Chart.Source G t n e) : G.originCta e = t.1.val := by
  obtain ⟨i,k,o,ev,rfl|issue⟩ := s
  · simp only [Exec.originCta,ev]; exact B.events.own_cta ev
  cases he : G.ev e <;> simp [Exec.issueOf,he] at issue
  subst i
  simp only [Exec.originCta,he]; exact B.events.own_cta ev

private theorem updated {I : Ids} [I.One] {H : Exec I E} {x : E} (up : H.mbUpdate x) :
    H.Reads x ∧ H.Writes x := by
  obtain ⟨u,hu⟩ : ∃ u, H.upd? x = some u := by
    rcases up with ⟨_,_,h⟩|h <;> exact ⟨_,h⟩
  cases hx : H.acc? x with
  | none => simp [Exec.upd?,hx] at hu
  | some y =>
    obtain ⟨p,o⟩ := y
    cases o <;> simp [Exec.upd?,hx] at hu
    refine ⟨by simp [Exec.Reads,hx,Op.reads],?_⟩
    unfold Exec.Writes
    split <;> simp [hx,Op.writes]

/-- A local conclusion on every occupied byte, with no obligation
even to exhibit a byte for an unused named barrier. -/
def Guarded (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (v : String) (offsets : List Nat) (use : LocalWord → Bool) : Prop :=
  ∀ (j : Fin ℓ.nctas) (w : LocalWord), use w → (∀ b, w = .mb b → b ∈ offsets) →
    ∀ {e l done}, ¬G.IsInit e → G.IsMemOp e → G.In e l → l ∈ LocalWord.fp v j w → G.Protected l done

theorem Blocks.Selected.protect {stop}
    (selectedRun : h.Selected a use win tape G name stop f tr)
    (scope : Blocks.Recorded (ℓ := ℓ) G v a.mode stop)
    (hr : (ℓ.prog d).Runs runs) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (setup : Startup s.crew s.sketch.start a entry m offsets)
    (reserve : ∀ (j : Fin ℓ.nctas) b, b ∈ offsets → Reserved G (LocalWord.fp v j (.mb b)))
    (fence : Fenced G entry) : Guarded (ℓ := ℓ) G v offsets use := by
  intro j w kept listed e l done ni mem hit byte
  have rules := (selectedRun.projects scope hr B ha inj hn setup reserve fence j).rules (tr j).checked ha
  obtain ⟨_,hf,limit,placed,_,_,accounts,loc⟩ := id selectedRun
  obtain ⟨begins,reads,idx,acc⟩ := accounts j
  have coveredReads : CutReads G f.limit := limit.symm ▸ scope.reads
  cases w with
  | bar id =>
    simp only [LocalWord.fp] at byte
    split at byte
    · obtain rfl := List.mem_singleton.mp byte
      exact h.named_protected hr B ha placed hf hn coveredReads loc kept ni mem hit reads idx rfl rules
    contradiction
  | mb b =>
    have covered : Reserved G (LocalWord.fp v j (.mb b)) := reserve j b (listed b rfl)
    have kind {x} (hi : ¬G.IsInit x) (hx : G.IsMemOp x) (hl : G.In x l) :
        G.Reads x ∨ G.IsMbarInit x := by
      rcases hx with rd | wr
      · exact .inl rd
      rcases covered hl byte (.inr wr) with init | fresh | up | query
      · contradiction
      · exact .inr fresh
      · exact .inl (updated up).1
      exact (Report.query_read query wr).elim
    obtain ⟨z,word,born⟩ := h.founded hr B ha inj hn hf coveredReads scope.seeds placed win tr setup setup.named fence j b
      (listed b rfl) covered (selectedRun.starts j) begins reads idx acc loc kept
      ⟨_,_,hit,byte,kind ni mem hit⟩
    obtain ⟨_,_,_,_,_,ev⟩ := born.1
    have fp := (scope.seeds.info born).1
    have hz : G.In z l := by rw [Exec.In,fp]; exact byte
    have notNamed : (a.mode (.mb b)).named = false := by
      have val : G.wv z = (a.mode (.mb b)).state 0 ∅ := word.value
      cases hm : a.mode (.mb b) <;> first | rfl | simp [Exec.wv,Exec.acc?,ev,hm,Mode.state] at val
    have inside : ∃ i, l = .byte v (some (j,none)) (b+i) := by
      simp only [LocalWord.fp] at byte
      split at byte
      · obtain ⟨i,_,eq⟩ := List.mem_map.mp byte
        exact ⟨_,eq.symm⟩
      contradiction
    apply word.protect rules ha hz
    · rintro x ⟨_,_,he⟩ inX _
      obtain ⟨_,rfl⟩ := inside
      simp [Exec.In,Exec.fp,he] at inX
      subst_vars
      rw [Exec.wv,he,B.events.initial_value he]
      rfl
    · simp [Exec.acc?,ev,Op.mapR,Op.defined]
    · intro x rd ro hl
      obtain ⟨_,_,_,_,fx,access,_⟩ := h.touches placed B hf hn coveredReads inj covered kept rd hl byte
      rcases access with mb | query
      · exact (ro (updated mb).2).elim
      obtain ⟨_,_,_,_,_,_,_,test|acq⟩ := Report.query_own query
      · exact .inr ⟨notNamed,fun l => by rw [Exec.In,Exec.In,fx,fp],_,_,_,_,_,_,_,test⟩
      exact .inl (h.acquire placed hf hn coveredReads kept hl byte acq trivial reads idx)
    · obtain ⟨_,rfl⟩ := inside
      rw [B.events.space]
      exact fun h => nomatch h
    intro _ x remote
    have hi := remote.not_init
    obtain ⟨hm,hl,_,ne⟩ := remote
    apply False.elim
    apply ne
    obtain ⟨_,rfl⟩ := inside
    obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := B.events
    rw [home]
    change G.originCta x = j.val
    rcases kind hi hm hl with rd | fresh
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,src⟩ := h.touches placed B hf hn coveredReads inj covered kept rd hl byte
      exact src.origin B
    have here := (scope.seeds.info (b := b) (j := j) (z := x) ⟨fresh,_,hl,byte⟩).2.2
    obtain ⟨_,_,_,_,_,he⟩ := fresh
    simp only [Exec.originCta,he]
    exact here

end

end Lachesis.Flow.Barriers

/-!
## All barriers on an admitted execution

Nothing here requires a phase formula, proof of a protocol-specific
order, or table of locations of actions in the instruction stream.
The path choices and separation of the reserved storage are explicit.
-/

namespace Lachesis.Flow.Barriers.Blocks

open Exec.Protocol Prog Front

variable {Q E : Type} [DecidableEq Q] {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {g : Schedule Q LocalWord Nat} {v : String} {finish : Q}
  {entry : BarId} {m : Nat} {offsets : List Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {win : Nat → Nat → Fin 32}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {cuts : Fin ℓ.nctas → List Q}
  {h : Blocks s d ℓ v finish}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {code : Fin ℓ.nctas → EventList}

theorem Complete.placed {stop}
    (account : h.Complete g win tape G name stop f code)
    (ready : s.Evidence d g)
    (setup : Startup s.crew s.sketch.start g entry m offsets)
    (hr : (ℓ.prog d).Runs runs) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (sources : ∀ tr, h.Selected g (fun _ => true) win tape G name stop f tr → Recorded (ℓ := ℓ) G v g.mode stop)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (reserve : ∀ (j : Fin ℓ.nctas) b, b ∈ offsets → Reserved G (LocalWord.fp v j (.mb b)))
    (fence : Fenced G entry) :
    Delivers ℓ G ∧ g.Placed G ∧ Guarded (ℓ := ℓ) G v offsets (fun _ => true) := by
  let chart j := f.chart f.marks name (h.thread j) (wins (ℓ := ℓ) win j)
  let layout j := (chart j).layout s.crew (code j) G
  obtain ⟨paths,reads,cover,_,all⟩ := account
  obtain ⟨_,ok⟩ := ready.phases
  obtain ⟨tr,label⟩ := g.scripts ready.valid ok paths
  have known := sources tr (all tr label)
  have projected j : (layout j).Projects g.mode (tr j).trace G := by
    have check := (all tr label).projects known hr B ha inj hn setup reserve fence j
    rw [marks_all,label] at check
    exact check
  obtain ⟨_,hf,bound,placed,_⟩ := id (all tr label)
  have delivery : Delivers ℓ G := h.delivers (mode := g.mode) (T := fun j => (tr j).trace) hr B ha inj hn hf placed
    (by rw [bound]; exact known.reads) reads
    (fun j => ready.indexed (paths j) (label j) (tr j).checked (reads j).winner) projected
  refine ⟨delivery,⟨_,tr,layout,projected,?_⟩,(all tr label).protect known hr B ha inj hn setup reserve fence⟩
  intro a hu
  obtain ⟨j,hj⟩ := cover a hu
  obtain ⟨w,hw⟩ := Chart.covered (reads j)
    (ready.indexed (paths j) (label j) (tr j).checked (reads j).winner) hj
  exact ⟨j,w,hw⟩

end Lachesis.Flow.Barriers.Blocks
