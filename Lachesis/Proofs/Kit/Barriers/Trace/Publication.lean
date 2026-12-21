import Proofs.Kit.Barriers.Trace.Guided

/-!
# Which arrivals did a named wait receive?

In the local role class all lanes of a warp contribute to a named
packet. The plan recovers a real synchronizing arrival from any of
them. Only the actual acquiring read must be present.
-/

namespace Lachesis.Flow.Barriers

open Front Exec.Protocol Prog

variable {ℓ : KLaunch} {d : KDecoded} {E Q : Type}
  {s : Description Q} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads}

def Delivers (ℓ : KLaunch) (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop :=
  ∀ {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {e n k b sc p y},
    t.1 = u.1 → t.2.val/32 = u.2.val/32 →
    G.ev e = .own t (t,n) k (.acc ⟨[.bar t.1 b],.read sc (.wait (.past p)) y⟩) →
    ∃ a m i x, G.ev a = .own u (u,m) i (.acc x) ∧ .bar t.1 b ∈ x.fp ∧ G.Obs a e ∧ G.Sync a e ∧
      G.tcgen05 a = false

theorem Blocks.delivers (h : Blocks s d ℓ v finish)
    (hr : (ℓ.prog d).Runs runs) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (hf : f.Valid runs name G) (placed : ∀ t, f.atWord t = LocalWord.fp v t.1)
    (inside : CutReads G f.limit)
    {win : Nat → Nat → Fin 32} {code : Fin ℓ.nctas → EventList}
    {mode : LocalWord → Mode} {T : Fin ℓ.nctas → List (Stamp LocalWord Nat)}
    (reads : ∀ j, (f.chart f.marks name (h.thread j) (wins (ℓ := ℓ) win j)).Reads s.crew (code j) runs G)
    (idx : ∀ j, s.crew.Indexed (wins (ℓ := ℓ) win j) (code j) mode (T j))
    (proj : ∀ j, ((f.chart f.marks name (h.thread j) (wins (ℓ := ℓ) win j)).layout s.crew (code j) G).Projects mode (T j) G) :
    Delivers ℓ G := by
  intro t u e n k b sc p y block warp ev
  obtain ⟨j,r,i,role,hi,rfl⟩ := h.cover t
  obtain ⟨l,s',a,role',hu,rfl⟩ := h.cover u
  change j = l at block
  subst l
  obtain rfl := ((h.coords j role hi).1.symm.trans warp).trans (h.coords j role' hu).1
  let t := h.thread j r i
  let u := h.thread j r a
  let z := f.chart (E := E) f.marks name (h.thread j) (wins (ℓ := ℓ) win j)
  obtain ⟨n',_,eq,_,own⟩ := Prog.own_name hn ev
  obtain rfl := Prod.mk.inj eq |>.2
  obtain ⟨row,atN,step⟩ := Option.bind_eq_some_iff.mp own
  have lt := inside ev (by simp [Exec.obj,Exec.acc?,ev,Op.mapR,Op.obj,Cond.obj])
  have emm := hf.emits _ _ _ atN lt
  obtain ⟨stage,fp,op,w,opt,hw⟩ := emm.waits step (by trivial)
  have recd := emm.reads _ _ hw
  have hw' : w = .bar b.val := by
    have addr := fp.trans recd.byte
    rw [placed] at addr
    exact (LocalWord.apart (v := v) (l := Loc.bar t.1 b) (c := t.1.val) (c' := t.1.val)
      (by rw [←addr]; simp [t]) (by simp [LocalWord.fp,b.isLt] : Loc.bar t.1 b ∈ LocalWord.fp v t.1 (.bar b.val))).2
  subst w
  have none' : opt = none := by
    cases opt with
    | none => rfl
    | some v =>
      have test := (recd.ifBit v rfl).1
      simp [ReadAt.access,test] at op
  subst opt
  have wait : (n,.wait (.bar b.val) none) ∈ f.marks t := Report.mem.mpr ⟨lt,List.mem_filter.mpr ⟨hw,rfl⟩⟩
  have actual : z.present G t n e := by rw [stage,fp,op] at ev; exact ev
  obtain ⟨m,x,y',mark,sent,obs,sync,plain⟩ := Chart.peerPost (reads j) (idx j)
    ((proj j).rules (idx j).cert ha) ha role hi hu wait actual
  obtain ⟨⟨_,_,_,_,event,_⟩,⟨a',k',o,atA,orig⟩,bytes⟩ :=
    Report.signal hf inj hn (t := u) (w := .bar b.val) mark sent
  have hit : G.In y' (.bar t.1 b) := by
    simp [Exec.In,bytes,placed,LocalWord.fp,b.isLt,u,t,thread]
  have read : G.Reads y' := by simp [Exec.Reads,event,Op.reads]
  have ni : ¬G.IsInit y' := by rintro ⟨_,_,he⟩; simp [Exec.acc?,he] at event
  obtain ⟨_,_,_,_,atY⟩ := (B.named hr h.unpaired ni (.inl read) hit).2.2.2.1
  obtain rfl := orig.resolve_right (by simp [Exec.issueOf,atY])
  cases o with
  | acc x => exact ⟨_,_,_,x,atA,by simpa [Exec.In,Exec.fp,atA,Ev.fp] using hit,obs,sync,plain⟩
  | _ => simp [Exec.acc?,atA] at event

end Lachesis.Flow.Barriers
