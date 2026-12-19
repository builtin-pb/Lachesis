import Proofs.Kit.Barriers.Wait.Progress
import Proofs.Kit.Warp.Blocks

/-!
# The three kinds of blocking records for single-CTA primitives

The object analysis comes from the instruction semantics. In the
phase case, keep the actual blocking record and its position, rather
than reclassifying the event by its footprint.
-/

namespace Lachesis.Flow.Barriers

open Front Warp Prog

section

variable {A Q E : Type} [LT A] {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k : Nat} {x : Ev Loc} {b : E}

theorem objects (unpaired : d.paired = false) (checked : d.body.all fun x => objectWaits x.2)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (hb : G.WaitsAt D b) (ev : G.ev b = .own t (t,i) k x) :
    AtPhase G t i b ∨ G.In b (.alloc t.1) ∨ ∃ m, G.In b (.meet t.1 (t.2.val/32) m) := by
  have blocks := hb.2.1
  cases x <;> simp only [Exec.blocks,Exec.acc?,ev] at blocks <;> try cases blocks
  case acc a =>
    have b' : a.op.blocks := by simpa using blocks
    obtain ⟨n,j,r,eq,atN,op⟩ := he.upTo.own_at ev
    cases eq
    obtain ⟨s,_,valid⟩ := valid_at (hr.1 t).choose_spec atN
    have ok : ∀ g z, (g,z) ∈ ((ℓ.prog d).env t).code → objectWaits z :=
      fun _ _ h => List.all_eq_true.mp checked _ h
    rcases object_wait (env_pair unpaired t) ok valid op b' with meet | ⟨l,alloc,mem⟩ | test
    · rw [env_meet] at meet
      exact .inr (.inr ⟨s.meets,by simp [Exec.In,Exec.fp,ev,Ev.fp,meet]⟩)
    · obtain rfl : Loc.alloc t.1 = l := Option.some.inj alloc
      exact .inr (.inl (by simp [Exec.In,Exec.fp,ev,Ev.fp,mem]))
    left
    obtain ⟨fp,operator⟩ := a
    change barrierWait operator at test
    unfold barrierWait at test
    split at test <;> first | contradiction | exact ⟨_,_,_,_,_,ev,trivial⟩

def InWarp (c : Fin ℓ.nctas) (r : Nat) (t : Fin ℓ.nctas × Fin ℓ.nthreads) :=
  t.1 = c ∧ t.2.val/32 = r

variable {win : Nat → Nat → Fin 32} {code : Fin ℓ.nctas → EventList}
  {pos : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → A}

theorem Blocks.per_warp (h : Blocks s d ℓ v finish)
    (checked : d.body.all fun x => objectWaits x.2)
    (wf : WellFounded ((· < ·) : A → A → Prop))
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (phase : ∀ {c r i n k x b}, r < s.crew.roles → i < s.crew.size r → G.WaitsAt D b →
      AtPhase G (h.thread c r i) n b →
      G.ev b = .own (h.thread c r i) (h.thread c r i,n) k x →
      Earliest G D pos (InWarp (ℓ := ℓ) c r) (pos (h.thread c r i) n) k →
      First G H (h.thread c) s.crew (code c) (wins (ℓ := ℓ) win c) (Exec.Protocol.LocalWord.fp v c) r)
    (room : ∀ {b c}, G.WaitsAt D b → G.In b (.alloc c) → G.AnswersLast H b)
    (meeting : ∀ {t n k b x m}, G.WaitsAt D b →
      G.ev b = .own t (t,n) k x → G.In b (.meet t.1 (t.2.val/32) m) →
      Earliest G D pos (InWarp (ℓ := ℓ) t.1 (t.2.val/32)) (pos t n) k → G.AnswersLast H b) :
    h.Local G H win code := by
  intro c r role paused
  have mem j (hj : j < s.crew.size r) : InWarp (ℓ := ℓ) c r (h.thread c r j) :=
    ⟨rfl,(h.coords c role hj).1⟩
  obtain ⟨b,i,hi,hb,ht⟩ := paused
  obtain ⟨a,t,n,l,x,ht',blocked,ev,early⟩ := Earliest.exists_of he wf pos
    (group := InWarp (ℓ := ℓ) c r) ⟨b,_,mem i hi,hb,ht⟩
  obtain ⟨u,v',j,hv,hj,rfl⟩ := h.cover t
  obtain ⟨eq,hw⟩ := ht'
  change u = c at eq
  rw [(h.coords _ hv hj).1] at hw
  subst u v'
  rcases objects h.unpaired checked hr he blocked ev with test | alloc | ⟨m,meet⟩
  · exact .inr (phase role hj blocked test ev early)
  · exact .inl ⟨a,blocked,room blocked alloc⟩
  exact .inl ⟨a,blocked,meeting blocked ev meet (by rw [(h.coords c role hj).1]; exact early)⟩

end

/-!
## Answering the first wait at a warp rendezvous

One peer position proof covers both ordinary meetings and the first
part of an allocation. Extra arrivals of later stages remain a separate
obligation only for an instruction that can have such a stage.
-/

section

variable {A E : Type} [LT A] {d : KDecoded} {ℓ : KLaunch}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k m : Nat} {x : Ev Loc} {b : E}
  {pos : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → A}

theorem meeting (unpaired : d.paired = false) (hw : ℓ.nthreads % 32 = 0) (tri : ∀ x y : A, x < y ∨ x = y ∨ y < x)
    (mono : ∀ t i j, j < (runs t).length → i < j → pos t i < pos t j)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (hang : G.HangAt D)
    (unfenced : ∀ g a b, (g, Instr.cpFenceProxy a b) ∉ d.body)
    (hp : G.RestrictsTo D H) (ha : H.Admitted)
    (hb : G.WaitsAt D b) (ev : G.ev b = .own t (t,i) k x)
    (hit : G.In b (.meet t.1 (t.2.val/32) m))
    (early : Earliest G D pos (InWarp (ℓ := ℓ) t.1 (t.2.val/32)) (pos t i) k)
    (tape : Tape ((ℓ.prog d).env t) (runs t))
    (ex : ∀ u : Fin ℓ.nctas × Fin ℓ.nthreads, u.1 = t.1 → u.2.val/32 = t.2.val/32 →
      (∀ e, G.thOf e = some u → D e) →
      ∃ s, Run ((ℓ.prog d).env u) ((ℓ.prog d).env u).start (runs u) s ∧ Exited ((ℓ.prog d).env u) s)
    (common : Visit (runs t) i (.meet t.1 (t.2.val/32) m) →
      ∀ u : Fin ℓ.nctas × Fin ℓ.nthreads, u.1 = t.1 → u.2.val/32 = t.2.val/32 →
        Required (ℓ.prog d) runs pos u (pos t i) ∧
        ∀ j, j < (runs u).length → pos u j = pos t i → Visit (runs u) j (.meet t.1 (t.2.val/32) m))
    (later : ∀ {j : Nat} {rec : StepOut Loc} {sm n v g z}, (runs t)[i]? = some rec →
      (rec.own[k]?).bind (·[j]?) =
        some (.acc ⟨[.meet t.1 (t.2.val/32) m],.read sm (.wait (.reached n)) v⟩) →
      ((ℓ.prog d).env t).code[(tape.st i).pc]? = some (g,z) → laterCount z → n ≠ 32 →
      Visit (runs t) i (.meet t.1 (t.2.val/32) m) →
      (∀ u : Fin ℓ.nctas × Fin ℓ.nthreads, u.1 = t.1 → u.2.val/32 = t.2.val/32 →
        ∃ j, j < (runs u).length ∧ pos u j = pos t i) →
      n = 33 ∧ Extra G D (.meet t.1 (t.2.val/32) m)) :
    G.AnswersLast H b := by
  have block := hb.2.1
  rcases (meet_counted unpaired hr.later he.upTo _ _ m).acc b hit (Exec.not_init_own ev) with
    ⟨_,_,_,_,_,event⟩ | ⟨_,_,_,_,_,event⟩ | ⟨u,r,l,sem,n,v,event⟩
  · simp [Exec.blocks,Exec.acc?,event,Op.blocks] at block
  · simp [Exec.blocks,Exec.acc?,event] at block
  cases ev.symm.trans event
  obtain ⟨_,j,rec,eq,hri,hstage⟩ := he.upTo.own_at event
  cases eq
  have hv := tape.step hri
  obtain ⟨pre,y,ord,mt,post,shape,⟨_,_,same⟩,_⟩ := meet_word unpaired hv hstage (List.mem_singleton_self _)
  have hmrec : MeetR rec (.meet t.1 (t.2.val/32) m) ⟨(tape.st i).pc,y⟩ mt.1 :=
    ⟨pre.length,0,by simp [shape,syncEvs,meetEv,env_meet,same]⟩
  have atMeet : Visit (runs t) i (.meet t.1 (t.2.val/32) m) := ⟨rec,hri,_,_,hmrec⟩
  obtain ⟨positive,count⟩ := count_step hv hmrec hstage
  have hall (u : Fin ℓ.nctas × Fin ℓ.nthreads) (hu : u.1 = t.1) (hw' : u.2.val/32 = t.2.val/32) :=
    early.arrived hr he hang unfenced mono tri (t := u) ⟨hu,hw'⟩ positive (ex u hu hw')
      (common atMeet u hu hw').1 (common atMeet u hu hw').2
  apply Warp.answer unpaired hw hr he hang hp ha event (fun u hu hw' => (hall u hu hw').2)
  by_cases hn : n = 32
  · exact .inl hn
  rcases count with eq | ⟨g,z,hcode,late⟩
  · exact (hn (eq.trans (peers (d := d) hw t))).elim
  exact .inr (later hri hstage hcode late hn atMeet (fun u hu hw' => (hall u hu hw').1))

end

end Lachesis.Flow.Barriers
