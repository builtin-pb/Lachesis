import Proofs.Snapshot.Fp4Gemm.LedgerSeed

/-! # Each mbarrier is one object from its initialization on

`word_use`: what a step of an object at a word is. `published`: the initialization of a word comes before every step of an object there. `seeds`: so the word is one object whose
writes are the ledger's payments, and it begins in the state the ledger's first lap begins with. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {e a q z : E} {t s : Thread ℓ} {m m' n : Nat} {c : Slot} {p : Spot}
  {r : StepOut Loc} {w : Word} {i : Instr Nat} {x : Seat}

/-- A unit's payment is a load's, or a commit's of the first CTA's MMA warp, which has passed its first fence. -/
theorem Pays.unit {k j : Nat} (due : x ∈ due w) (pay : Pays ℓ w n x t p (.unit k j)) :
    p.pc ∈ ships ∨ kind t = 4 ∧ rank t = 0 ∧ (⟨1,0,1,0,467⟩ : Spot) < p := by
  cases w with
  | full z g =>
    obtain ⟨_,_,_,rfl,e⟩ := pay
    rcases due_full due with ⟨h,_⟩ | ⟨h,_⟩
    · rw [ite_eq_left h] at e; cases e
    · exact .inl h
  | empty u g => obtain ⟨w4,r0,_,rfl,_⟩ := pay; exact .inr ⟨w4,r0,by rw [Spot.lt_def]; dsimp only [inStep]; generalize (5*n+g) / steps ℓ = i; omega⟩
  | accFull u => obtain ⟨w4,r0,_,rfl,_⟩ := pay; exact .inr ⟨w4,r0,by earlier⟩
  | accEmpty z => obtain ⟨_,_,_,_,e⟩ := pay; cases e
  | paired u => obtain ⟨_,_,_,_,_,e⟩ := pay; cases e

theorem Pays.pair {ref : Ref} (pay : Pays ℓ w n x t p ref) : w.home / 2 = pair t := by
  cases w <;> simp only [Pays] at pay <;> simp only [Word.home] <;> omega

theorem held_real (obj : G.obj e) : ¬G.IsInit e := by rintro ⟨_,_,init⟩; simp [Exec.obj,acc?,init] at obj

/-- What keeps the thread's earlier events in the view: a step of an object, or an issue. -/
theorem holds_on {T : Tale v live wins} (A : At T e t m c r) (obj : G.obj e) : Project.Held G t m e := by
  obtain ⟨t',i,r',pos,row,kind⟩ := v.index.access (.inr obj) (held_real obj)
  rw [A.pos] at pos; cases pos
  rcases kind with ⟨k,j,a,_,_,ev⟩ | ⟨k,j,b,name,_⟩
  · exact .object ev obj (obj_reads obj)
  · exact v.index.heldUnit (v.run t) name

/-- An event of an earlier call, where its stage holds nothing else. -/
theorem Did.event {T : Tale v live wins} (R : Did T t p m' r) (held : Project.Held G t m e) (lt : m' < m) {k : Nat} {y : Ev Loc} (single : r.own[k]? = some [y]) :
    ∃ q, v.name q = .own t m' k 0 ∧ G.ev q = .own t (t,m') k y ∧ (G.IsWait q → G.Before q e) := v.index.prior held lt R.row single

/-- **A step of an object that reaches a word** is on the whole word, by a thread of its pair, after the cluster barrier's last round; it is a
payment or it writes nothing. -/
theorem word_use (T : Tale v live wins) (real : w.Real ℓ) (obj : G.obj e) {l : Loc} (hl : l ∈ w.fp) (at_ : G.In e l) : G.fp e = w.fp ∧ ∃ t m c r, At T e t m c r ∧
    heading 156 < c.spot ∧ w.home / 2 = pair t ∧ (G.Writes e → ∃ n x q, x ∈ due w ∧ Pays ℓ w n x t c.spot q ∧ v.name e = q.name t m) := by
  obtain ⟨_,o,rfl,ho⟩ := (Word.word8 real).octet hl
  obtain ⟨home,_,_⟩ := Word.mem_fp.mp hl
  obtain ⟨t,m,c,r,A,⟨_,_,_,no,_⟩ | ⟨w',n,x,q,real',due,pay,name⟩ | ⟨no,late,a,al,bytes'⟩⟩ := traffic T (.inr obj) (held_real obj) at_ ho
  · rw [no] at obj; cases obj
  · have fp := (paid T (A.post real' due pay name)).2
    obtain rfl := Word.apart real real' hl (by rw [← fp]; exact at_)
    have := (by decide : ∀ q ∈ payLines, 156 < q) _ (pay.line due).1
    exact ⟨fp,t,m,c,r,A,by earlier,pay.pair,fun _ => ⟨n,x,q,due,pay,name⟩⟩
  · rw [Exec.In,bytes'] at at_
    obtain ⟨u,_,_⟩ := octet_mem.mp at_
    have := Word.bounds real
    exact ⟨by rw [bytes',Word.fp,← home,u,show a = w.off by omega],t,m,c,r,A,by earlier,by rw [← home,u]; rfl,fun wr => (no wr).elim⟩

/-- **The initialization of a word comes before every step of an object there.** -/
theorem published (T : Tale v live wins) (real : w.Real ℓ) (obj : G.obj e) (fp : G.fp e = w.fp) :
    ∃ z, Seeded v live wins w z ∧ G.Cause z e := by
  obtain ⟨_,t,m,c,r,A,after',same,writes⟩ := word_use T real obj (Word.mem_fp.mpr ⟨rfl,le_rfl,by omega⟩) (by rw [Exec.In,fp]; exact Word.mem_fp.mpr ⟨rfl,le_rfl,by omega⟩)
  -- The use lies after the round, and its thread is of the word's pair.
  have held := holds_on A obj
  obtain ⟨j,rj,ltj,J⟩ := before T A.le A.slot (gated t (wins t)).2.2 after'
  obtain ⟨_,rec⟩ := J.round (ltj.le.trans A.le)
  obtain ⟨q,_,hq,_⟩ := J.event held ltj rec
  -- Its initializer arrived in that round after the initialization.
  obtain ⟨s,home,made⟩ := seeder T.host T.picks real
  have pairs : pair s = pair t := by rw [← same,← home]; rfl
  obtain ⟨a,o',y,i,li,⟨ca,hca,sa⟩,ha,obs⟩ := round_seen T pairs hq
  have heldA : Project.Held G s i a := by
    refine .object ha ?_ ?_ <;> simp [Exec.obj,Exec.Reads,acc?,ha] <;> rfl
  obtain ⟨f,rf,ltf,F⟩ := before T li hca (gated s (wins s)).1 (by rw [sa]; earlier)
  have low : w.line < 124 := (by decide : ∀ x ∈ seeds0 ++ seeds5, x.1 < 124) _ (Word.seed real)
  obtain ⟨cf,hcf,_,sf⟩ := F.slot
  obtain ⟨k,rk,ltk,K⟩ := before T (ltf.le.trans li) hcf made (by rw [sf]; earlier)
  have runf := F.took
  change Took _ _ (.fence (.restricted .mbarInit)) _ _ at runf
  obtain ⟨rfl,_⟩ := Shape.fence runf
  obtain ⟨g,_,hg,_⟩ := F.event heldA ltf (k := 0) rfl
  have runk := K.took
  rw [Word.init_call real] at runk
  obtain ⟨_,_,rfl⟩ := T.host.seeds_record (p := heading w.line) (Word.seed real) runk
  obtain ⟨z,hz,_⟩ := K.event heldA (ltk.trans ltf) (k := 0) rfl
  obtain ⟨ck,hck,opk,atk⟩ := K.slot
  have seeded : Seeded v live wins w z := ⟨s,home,k,ck,(ltk.trans ltf).le.trans li,hck,opk,atk,hz⟩
  obtain ⟨s',k',_,pos',ez⟩ := seeded.ev T real
  rw [hz] at pos'; cases pos'
  refine ⟨z,seeded,?_⟩
  have hx := v.index.part.events
  have init : G.IsMbarInit z := ⟨_,_,_,_,_,ez⟩
  have sync := Project.Cluster.carried hx (T.host.clu_same pairs) ha hq obs init hg (hx.order ez hg (.inl ltk)) (hx.order hg ha (.inl ltf))
  -- From the round's wait on, the thread's order carries it.
  have reach {f : E} (way : G.BasePath q f) : G.BaseCause z f := sync.path way
  have plain {f : E} {l : Nat} {y : Ev Loc} (hf : G.ev f = .own t (t,m) l y) (ord : G.tcgen05 f = false) : G.BasePath q f :=
    (CausalPo.ordinary (hx.order hq hf (.inl ltj)) (by rw [tcgen05,hq]) ord).base
  obtain ⟨t',i',r',pos',row',kind'⟩ := v.index.access (.inr obj) (held_real obj)
  rw [A.pos] at pos'; cases pos'
  obtain rfl := Option.some.inj (A.row.symm.trans row')
  rcases kind' with ⟨k₁,j₁,⟨fp₁,op₁⟩,name,_,he⟩ | ⟨u₁,j₁,b₁,name,at₁,_,wr₁⟩
  · refine (reach (plain he ?_)).cause (by rintro rfl; simp [Exec.obj,acc?,ez,Op.obj,Op.mapR] at obj) (proxy_own ez) (proxy_own he)
    cases op₁ with
    | rmw s₁ up _ _ =>
      obtain ⟨n,x,q,due,pay,name⟩ := writes (by simp [Exec.Writes,acc?,he]; rfl)
      have := (paid T (A.post real due pay name)).1
      simp only [Exec.upd?,acc?,he,Op.mapR,Option.some.injEq] at this
      rw [tcgen05,he,this]; rfl
    | _ => rw [tcgen05,he]
  obtain ⟨_,b₂,hu₂,hb₂,_,wr,f,_,ue,nf⟩ := v.index.unitAt name row'
  refine .inr (.inr ⟨init,obj,f,by rw [Exec.issueOf,ue],?_⟩)
  have ev := v.index.atName f
  rw [nf] at ev
  obtain ⟨y₁,here,_⟩ := Option.map_eq_some_iff.mp ev
  have hf := v.index.own nf row' (by simpa only [ownAt,row',Option.bind_some] using here)
  obtain ⟨n,x,q',due,pay,name'⟩ := writes (wr.mpr (by rw [hu₂,Option.bind_some,hb₂] at at₁; cases at₁; exact wr₁))
  obtain rfl : q' = .unit u₁ j₁ := by rw [name] at name'; cases q' <;> simp [Ref.name] at name' ⊢; exact ⟨name'.1.symm,name'.2.symm⟩
  rcases pay.unit due with ship | ⟨w4,r0,past⟩
  · refine reach (plain hf ?_)
    rcases ((gives T.host A.made (pay.line due).1).record T.host A.took).1 0 u₁ y₁ (by simpa only [ownAt,row',Option.bind_some] using here) with
      ⟨_,_,_,_,_,_,_,_,due',pay',_⟩ | ⟨⟨_,rfl,is⟩,_⟩
    · exact absurd ((pay'.line due').2.1.who (pay.line due).1) ((by decide : ∀ q ∈ ships, ¬(q = 244 ∨ q = 757 ∨ q = 878)) _ ship)
    · rw [tcgen05,hf,is ship]; rfl
  have fenced : Made t (wins t) ⟨1,0,1,0,467⟩ :=
    (made_iff (by decide : 467 ∈ control)).mpr (.inr (.inl ⟨0,turns_pos T.host t,.inr (.inl ⟨0,by simpa [Role.bodies,role,w4] using steps_pos T.host,rfl,by simp [Role.inStep,role,w4,r0]⟩)⟩))
  obtain ⟨k',rk',ltk',K'⟩ := before T A.le A.slot fenced past
  have run' := K'.took
  change Took _ _ (.fence .tcAfter) _ _ at run'
  obtain ⟨rfl,_⟩ := Shape.fence run'
  obtain ⟨b,_,hb,_⟩ := K'.event held ltk' (k := 0) rfl
  have cross : j < k' := J.lt K' (by earlier)
  have first : G.CausalPo q b := .of (hx.order hq hb (.inl cross)) (.inr (.inr (.inl (by rw [tcAfterFence,hb]))))
  by_cases direct : G.tcgen05 f = false
  · exact reach (plain hf direct)
  exact reach (first.base.trans (CausalPo.base (.of (hx.order hb hf (.inl ltk')) (.inl (by rw [show G.tcgen05 b = true by rw [tcgen05,hb]]; exact (Bool.eq_true_of_not_eq_false direct).symm)))))

/-- **A write of an mbarrier's byte** initializes the mbarrier there, or is a payment. -/
theorem mbar_write (T : Tale v live wins) {u o : Nat} (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (octet u o)) (ho : Valid.gauge o) :
    (G.obj e = false ∧ Begins v live wins u o e) ∨ G.obj e = true ∧ ∃ w n x, (ledger T).Post w n x e := by
  obtain ⟨t,m,c,r,A,⟨o',n,seed,no,name,rfl,lo,hi⟩ | ⟨w,n,x,q,real',due,pay,name⟩ | ⟨no,_⟩⟩ := traffic T (.inl wr) real at_ ho
  · exact .inl ⟨no,_,o',n,seed,A.began seed name,lo,hi⟩
  · have post := A.post real' due pay name
    exact .inr ⟨(update_facts (paid T post).1 rfl).2.2.1,w,n,x,post⟩
  · exact (no wr).elim

/-- **A word where some step of an object is in the view is one object**: the ledger's payments are its only writes after its
initialization, which leaves it in the state the first lap begins with. -/
theorem seeds (T : Tale v live wins) (real : w.Real ℓ) (present : ∃ e, G.obj e ∧ G.fp e = w.fp) :
    ∃ z, Object G z ((ledger T).Edit w) ∧ G.wv z = ((ledger T).batch w 0).state ((ledger T).kind w) 0 ∅ ∧ G.fp z = w.fp := by
  obtain ⟨e,obj,fp⟩ := present
  have hl : octet w.home w.off ∈ w.fp := Word.mem_fp.mpr ⟨rfl,by omega,by omega⟩
  obtain ⟨z,seeded,_⟩ := published T real obj fp
  obtain ⟨t,m,_,_,hz⟩ := seeded.ev T real
  have word : G.fp z = w.fp := by rw [Exec.fp,hz]; rfl
  refine ⟨z,⟨⟨_,by rw [Exec.In,word]; exact hl⟩,by rw [Exec.Writes,acc?,hz]; rfl,by simp [Exec.Reads,acc?,hz,Op.reads,Op.mapR],?_,
    fun _ ⟨_,_,post⟩ l => by rw [Exec.In,Exec.In,word,(paid T post).2],fun a obj' same => .inr ?_⟩,?_,word⟩
  · rintro a wr ⟨l,atA,atZ⟩
    by_cases init : G.IsInit a
    · exact .inl ⟨init,by simp [Exec.IsInit,hz]⟩
    right
    rw [Exec.In,word] at atZ
    obtain ⟨_,o,rfl,ho⟩ := (Word.word8 real).octet atZ
    obtain ⟨rfl,_,_⟩ := Word.mem_fp.mp atZ
    rcases mbar_write T wr init atA ho with ⟨_,q,o',n,seed,began,lo,hi⟩ | ⟨_,w',n,x,post⟩
    · have same := seeds_apart _ seed _ (Word.seed real) (by dsimp only; omega) (by dsimp only; omega)
      cases same
      exact .inl (began.one T seed seeded)
    · obtain rfl := Word.apart real post.2.1 atZ (by rw [← (paid T post).2]; exact atA)
      exact .inr ⟨n,x,post⟩
  · have atA := (same (octet w.home w.off)).mpr (by rw [Exec.In,word]; exact hl)
    obtain ⟨z',seeded',cause⟩ := published T real obj' (word_use T real obj' hl atA).1
    rwa [seeded.one T (Word.seed real) seeded']
  · rw [Exec.wv,acc?,hz]
    change Val.mbar (MbState.fresh _) = _
    simp [ledger,Batch.state,Batch.arrivals,Batch.balance,MbState.fresh]

end Lachesis.Fp4
