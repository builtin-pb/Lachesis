import Proofs.Snapshot.Shared.Project.Meeting

/-! # Passing a broadcast on an issued run or a stalled prefix -/

namespace Lachesis.Project
open Warp Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {p m c u w i j : Nat}

/-- A wait is answered in a fully admitted execution. If only a
restriction is admitted, use validity of the original continuation. -/
def Support (x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)) : Prop :=
  (∃ E : Type, ∃ G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E,
    (ℓ.prog d).Executes runs G ∧ G.Admitted) ∨
  ∀ t i, i < (runs t).length → ((x t).st i).fault = false

theorem Support.source (s : Support x) (whole : ℓ.nthreads % 32 = 0)
    (issued : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (met : (ℓ.prog d).Met runs) {o ins v}
    (ev : ownAt runs t i 0 0 = some (.meet (.meet u w m) o ins))
    (wait : ownAt runs t i 1 0 = some (.acc ⟨[.meet u w m],
      .read .weak (.wait (.reached ((ℓ.prog d).env t).peers)) v⟩))
    (fault : ins 0 = none → ((x t).st (i+1)).fault = true) (next : i+1 < (runs t).length) :
    ∃ a, ins 0 = some a := by
  rcases s with ⟨_,_,events,adm⟩ | live
  · rw [Warp.peers whole] at wait
    obtain ⟨_,hb⟩ := events.own_event wait
    exact Option.isSome_iff_exists.mp
      (instance_full whole issued met events.upTo (covered events) adm ev hb 0)
  cases h : ins 0 with
  | some a => exact ⟨a,rfl⟩
  | none => exact (Bool.false_ne_true ((live _ _ next).symm.trans (fault h))).elim

/-- A warp passes a shuffle from lane 0 where the wait of each lane that `Need` names is answered; so are those that
issue again. -/
theorem Together.shuffle {dst pred' val : Nat} {a : Src Nat} (f : Together x u w p m c) (met : (ℓ.prog d).Met runs)
    (Need : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → Prop) (again : ∀ y j, j+1 < (runs y).length → Need y j)
    (source : ∀ y j, Need y j → ∀ {o ins v}, ownAt runs y j 0 0 = some (.meet (.meet u w m) o ins) →
      ownAt runs y j 1 0 = some (.acc ⟨[.meet u w m],.read .weak (.wait (.reached ((ℓ.prog d).env y).peers)) v⟩) →
      (ins 0 = none → ((x y).st (j+1)).fault = true) → ∃ a, ins 0 = some a)
    (site : d.body[p]? = some (none,.shfl .idx dst pred' a (.imm 0) (.imm 31) (.imm full)))
    (apart : dst ≠ pred') (fits : val < 2^32)
    (read : ∀ y : Fin ℓ.nctas × Fin ℓ.nthreads, y.1.val = u → y.2.val / 32 = w →
      ∀ j, j < (runs y).length → ((x y).st j).pc = p → ((x y).st j).val ((ℓ.prog d).env y) a = some val)
    (ht : t.1.val = u) (hw : t.2.val / 32 = w) (b : Frontier (x t) i p m c) (lt : i < (runs t).length) :
    Frontier (x t) (i+1) (p+1) (m+1) c ∧
      (Need t i → ((x t).st (i+1)).fault = false ∧ ((x t).st (i+1)).regs dst = some val) := by
  apply f.check (A := (· = val)) (Q := fun t i => Frontier (x t) (i+1) (p+1) (m+1) c ∧
    (Need t i → ((x t).st (i+1)).fault = false ∧ ((x t).st (i+1)).regs dst = some val)) met _ ht hw b lt
  intro y hy yw j bound lt
  obtain ⟨pc,clock⟩ := bound.active lt
  have code := site
  rw [← pc] at code
  have step := ((x y).step (List.getElem?_eq_getElem lt)).broadcast clock.clean code
    (read y hy yw j lt pc) fits apart
  rw [clock.word,pc] at step
  obtain ⟨ins,meet,reply⟩ := step
  have addr : ((ℓ.prog d).env y).meet m = .meet u w m := by rw [← hy,← yw]; rfl
  rw [addr] at meet reply
  have present : ownAt runs y j 0 0 = some (.meet (.meet u w m) ⟨p,val⟩ ins) := by
    simp only [ownAt,List.getElem?_eq_getElem lt,Option.bind_some]; exact meet
  refine ⟨val,ins,present,rfl,fun ok agrees => ?_⟩
  obtain ⟨⟨count,clu,chosen⟩,⟨v,hv⟩,fault,after⟩ := reply ok
  have wait : ownAt runs y j 1 0 = some (.acc ⟨[.meet u w m],
      .read .weak (.wait (.reached ((ℓ.prog d).env y).peers)) v⟩) := by
    simp only [ownAt,List.getElem?_eq_getElem lt,Option.bind_some]; exact hv
  have success (need : Need y j) : ((x y).st (j+1)).fault = false ∧ ((x y).st (j+1)).pc = p+1 ∧
      ((x y).st (j+1)).regs dst = some val := by
    obtain ⟨a,ha⟩ := source y j need present wait (fun h => (fault h).1)
    have out := after a ha
    rw [agrees 0 a ha] at out
    exact out
  refine ⟨bound.advance (by omega) (by omega) (fun _ => ⟨?_,count.le⟩) ?_,
    fun need => ⟨(success need).1,(success need).2.2⟩⟩
  · cases h : ins 0 with
    | some a => exact (after a h).2.1.le
    | none => exact (fault h).2.le.trans (Nat.le_succ _)
  intro next
  obtain ⟨hf,hp,_⟩ := success (again y j next)
  simp only [hf,Bool.toNat_false,Nat.add_zero] at count
  exact ⟨hp,hf,count,clu.trans clock.round,by rw [chosen]; exact clock.eligible⟩

theorem Together.broadcast {dst pred' val : Nat} {a : Src Nat} (f : Together x u w p m c)
    (s : Support x) (whole : ℓ.nthreads % 32 = 0)
    (issued : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (met : (ℓ.prog d).Met runs)
    (site : d.body[p]? = some (none,.shfl .idx dst pred' a (.imm 0) (.imm 31) (.imm full)))
    (apart : dst ≠ pred') (fits : val < 2^32)
    (read : ∀ y : Fin ℓ.nctas × Fin ℓ.nthreads, y.1.val = u → y.2.val / 32 = w →
      ∀ j, j < (runs y).length → ((x y).st j).pc = p →
        ((x y).st j).val ((ℓ.prog d).env y) a = some val)
    (ht : t.1.val = u) (hw : t.2.val / 32 = w) (b : Frontier (x t) i p m c) :
    Frontier (x t) (i+1) (p+1) (m+1) c ∧
      (i+1 < (runs t).length → ((x t).st (i+1)).regs dst = some val) := by
  by_cases done : (runs t).length ≤ i
  · exact ⟨b.advance (by omega) (by omega) (by intros; omega) (by intros; omega),by intros; omega⟩
  exact (f.shuffle met (fun y j => j+1 < (runs y).length) (fun _ _ => id)
    (fun _ _ next _ _ _ ev wait fault => s.source whole issued met ev wait fault next) site apart fits read ht hw b
    (by omega)).imp_right fun h next => (h next).2

end Lachesis.Project
