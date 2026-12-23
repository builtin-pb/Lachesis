import Proofs.Snapshot.Shared.Project.Reunion
import Proofs.Snapshot.Shared.Project.Index
import Proofs.Kit.Warp.Order

/-! # What a warp barrier orders

A lane that has passed `bar.warp.sync` has seen every lane of its warp arrive at that same line. -/
namespace Lachesis.Project.Rejoin
open Warp Front Exec Flow

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  (x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)) (I : Index (ℓ.prog d) runs G name)
  (issued : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) (met : (ℓ.prog d).Met runs)
  (ad : G.Admitted) (whole : ℓ.nthreads % 32 = 0)
  {t s : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k k' : Nat} {r : StepOut Loc} {y z : E} {q : Ev Loc}
local notation "Eₜ" => Prog.env (ℓ.prog d) t

theorem record {e : Env Nat Loc} {s z : State} {m : Src Nat} (run : Took e s (.barWarp m) r z) (ok : r.own.length ≠ 1 ∨ z.fault = false) :
    ∃ mt, r = ⟨syncEvs e s 0 true mt,[]⟩ ∧ MeetOk s mt.1 = true ∧ z.pc = s.pc+1 := by
  obtain ⟨mt,step⟩ := run
  simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,step⟩ := step
  split at step
  · rename_i good
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
    exact ⟨mt,by simp,by simpa using good,rfl⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
  simp at ok

include x I issued met ad whole

/-- **A lane past `bar.warp.sync` has seen each lane of its warp arrive at that line.** -/
theorem seen {m : Src Nat} (cta : s.1 = t.1) (warp : s.2.val/32 = t.2.val/32)
    (site : d.body[((x t).st j).pc]? = some (none,.barWarp m)) (pos : name z = .own t j 1 0) :
    ∃ i y v, ((x s).st i).pc = ((x t).st j).pc ∧ i < (runs s).length ∧ name y = .own s i 0 1 ∧
      G.ev y = .own s (s,i) 0 (.acc ⟨[(Eₜ).meet ((x t).st j).meets],
        .rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none v⟩) ∧ G.BasePath y z := by
  have line {t' : Fin ℓ.nctas × Fin ℓ.nthreads} {j' : Nat} {r' : StepOut Loc} (row : (runs t')[j']? = some r')
      (site : d.body[((x t').st j').pc]? = some (none,.barWarp m)) (ne : r' ≠ ⟨[],[]⟩) (many : r'.own.length ≠ 1) :
      ∃ mt, r' = ⟨syncEvs ((ℓ.prog d).env t') ((x t').st j') 0 true mt,[]⟩ ∧ MeetOk ((x t').st j') mt.1 = true := by
    rcases (x t').step row with valid|⟨_,empty,_⟩
    swap; · exact (ne empty).elim
    obtain ⟨_,_,_,_,facts⟩ := stepFacts valid
    have ok : Took ((ℓ.prog d).env t') ((x t').st j') (.barWarp m) r' ((x t').st (j'+1)) := by
      unfold Valid at valid
      rw [show ((ℓ.prog d).env t').code[((x t').st j').pc]? = some (none,.barWarp m) from site] at valid
      rcases post_of_step valid with ok|⟨_,empty,_⟩
      · exact ok.2
      exact (ne empty).elim
    obtain ⟨mt,eq,good,_⟩ := record ok (.inl many)
    exact ⟨mt,eq,good⟩
  have live := I.record (e := z) (t := t) (i := j) (by rw [pos]; rfl)
  obtain ⟨r,row⟩ : ∃ r, (runs t)[j]? = some r := ⟨_,List.getElem?_eq_getElem live⟩
  have at_ := I.atName z
  rw [pos] at at_
  simp only [Prog.evAt,ownAt,row,Option.bind_some,Option.map_eq_some_iff] at at_
  obtain ⟨ev,occ,_⟩ := at_
  have long : r.own.length ≠ 1 := by
    intro one
    obtain ⟨S,hS,_⟩ := Option.bind_eq_some_iff.mp occ
    have := (List.getElem?_eq_some_iff.mp hS).1
    omega
  obtain ⟨mt,rfl,good⟩ := line row site (by rintro rfl; simp at occ) long
  have hz := I.own pos row (by rfl)
  rw [Warp.peers whole] at hz
  have cov : Covered runs G := by
    intro a t i k l sm y k' j' sem n v ha lt there
    refine I.part.earlier ha (by rw [Exec.obj,Exec.acc?,ha]; rfl) (by rw [Exec.Reads,Exec.acc?,ha]; rfl) (.inr ⟨rfl,lt⟩) there
  obtain ⟨w,arr,rf,y,⟨i,k,sm,v,hy,j',o,ins,hm⟩,le⟩ := joined whole issued I.part.events cov ad hz
    (congrArg Fin.val cta) warp
  have offer := (met t j 0 0 _ _ _ (by rw [ownAt,row]; rfl) (((ℓ.prog d).env s).lane) o).mpr ⟨s,i,k,j',ins,hm,rfl⟩
  have same : o.site = ((x t).st j).pc := by
    unfold MeetOk Offers.all at good
    have := List.all_eq_true.mp good _ (List.mem_finRange (((ℓ.prog d).env s).lane))
    rw [offer] at this
    simpa using this
  obtain ⟨i',jy,ei,posY,occY⟩ := Prog.own_name I.atName hy
  obtain rfl := (Prod.mk.inj ei).2
  obtain ⟨q,rowS,partS⟩ := Option.bind_eq_some_iff.mp occY
  have manyS : q ≠ ⟨[],[]⟩ := by rintro rfl; simp at partS
  have valid : Valid ((ℓ.prog d).env s) ((x s).st i) q ((x s).st (i+1)) := by
    rcases (x s).step rowS with valid|⟨_,empty,_⟩
    · exact valid
    exact (manyS empty).elim
  obtain ⟨pre,arg,ord,mt',post,own,_,_,only,_⟩ := meet_word valid partS (List.mem_singleton_self _)
  rw [ownAt,rowS] at hm
  obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ hm
  have pc : ((x s).st i).pc = ((x t).st j).pc := by
    rw [← same]
    simp only [Option.bind_some,own,List.append_assoc] at hm
    rw [List.getElem?_append_right le_rfl] at hm
    simp only [Nat.sub_self,syncEvs,List.cons_append,List.getElem?_cons_zero,Option.bind_some,meetEv,
      Option.some.injEq,Ev.meet.injEq] at hm
    rw [← hm.2.1]
  obtain ⟨mtS,rfl,_⟩ := line rowS (by rw [pc]; exact site) manyS (by
    rw [own]
    simp only [syncEvs,List.length_append,List.length_cons,List.length_nil]
    omega)
  generalize pre.length = k at hy partS posY
  obtain ⟨rfl,rfl,rfl⟩ : k = 0 ∧ jy = 1 ∧ sm = .strong (.relaxed,.release) .cta := by
    match k,jy with
    | 0,0 => simp [syncEvs,meetEv] at partS
    | 0,1 => simp [syncEvs] at partS; exact ⟨rfl,rfl,partS.2.1.symm⟩
    | 0,n+2 => simp [syncEvs] at partS
    | 1,0 => simp [syncEvs] at partS
    | 1,n+1 => simp [syncEvs] at partS
    | n+2,_ => simp [syncEvs] at partS
  refine ⟨i,y,v,pc,(List.getElem?_eq_some_iff.mp rowS).1,posY,hy,?_⟩
  classical
  have hC := meet_counted issued I.part.events t.1 (t.2.val/32) ((x t).st j).meets
  let A := (Exec.Counted.finite I.part.events ((Eₜ).meet ((x t).st j).meets)).toFinset
  have hA : ∀ a, a ∈ A ↔ G.Arrival ((Eₜ).meet ((x t).st j).meets) a := by simp [A]
  have fp : G.CountedFp [(Eₜ).meet ((x t).st j).meets] A := Exec.CountedFp.of_word ad
    (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) fun a ha => by
      obtain ⟨_,_,_,_,u,he⟩ := (hA a).1 ha
      exact ⟨_,_,_,_,_,u,he,rfl,fun v => by cases v <;> simp [Upd.eval]⟩
  have moral : G.MorallyStrong y z := Exec.MorallyStrong.of_cta hy hz
    (by rw [I.part.events.own_cta hy,I.part.events.own_cta hz]; exact congrArg Fin.val cta) rfl rfl
  have hop : (∃ l, G.rf w l z) ∧ G.AtomicWith w z := by
    obtain ⟨_,_,_,_,_,he⟩ := id arr
    exact ⟨⟨_,rf⟩,Exec.AtomicWith.of_obj he hz rfl rfl⟩
  have obs : Relation.TransGen (fun a b => (∃ l, G.rf a l b) ∧ G.AtomicWith a b) y z := by
    rcases le with rfl|co
    · exact .single hop
    exact .tail (fp.chain ad y ((hA y).2 ⟨_,_,_,_,_,hy⟩) w ((hA w).2 arr) co) hop
  exact (Exec.Sync.of_obs (.inr ⟨obs,moral⟩) (by rw [Exec.rel,Exec.acc?,hy]; rfl)
    (Exec.heads_own hz rfl (by simp [Op.query])) (by rw [Exec.acq,Exec.acc?,hz]; rfl) moral
    (by rintro rfl; cases hy.symm.trans hz)).base (Exec.not_restrictedFence_acc hy) (Exec.not_restrictedFence_acc hz)

end Lachesis.Project.Rejoin
