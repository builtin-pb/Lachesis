import Proofs.Snapshot.Fp4Gemm.Defined
import Proofs.Snapshot.Fp4Gemm.HandleStops
import Proofs.Snapshot.Fp4Gemm.HandleGate
import Proofs.Snapshot.Fp4Gemm.Space
import Proofs.Snapshot.Shared.Project.Gather
import Proofs.Snapshot.Fp4Gemm.Static.Shape

/-! # Who has come through the head

A thread that passed the cluster barrier's third round has seen every thread of its cluster arrive there. So each of them is
at least at its third arrival: in an execution as in a stall, no lane of the cluster stands before it. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {t s : Thread ℓ} {m n : Nat} {c : Slot}

/-- **Whoever has waited at the cluster barrier's third round has seen every thread of the cluster there.** -/
theorem all_came (R : Reach v live) (n : Reckoned) (h : Host ℓ) (won : Elections ℓ program runs wins) (steps : Steps ℓ) (fetch : Fetches v)
    (hm : m < live t) (hc : (tape t (wins t))[m]? = some c) (spot : c.spot = ⟨0,0,0,0,156⟩)
    (prior : ∀ m' ≤ m, ∀ a : Slot, (tape t (wins t))[m']? = some a → a.Good (v.run t) m') (same : pair s = pair t)
    {k : Nat} {a : Slot} (hk : (tape s (wins s))[k]? = some a) (there : a.spot = ⟨0,0,0,0,125⟩) : k ≤ live s := by
  have holds' {y : Thread ℓ} {i : Nat} (le : i ≤ (tape y (wins y)).length) (pre : ∀ m' < i, ∀ a : Slot, (tape y (wins y))[m']? = some a → a.Good (v.run y) m') :=
    holds n h (v.run y) (v.start y) (fun m c hc prior => at_slot h v y (wins y) hc prior) le pre
  obtain ⟨yes,count⟩ := half_here (i := 5) rfl hc spot
  have len := (List.getElem?_eq_some_iff.mp hc).1
  have clu : ((v.run t).st m).clu = 5 := (holds' len.le fun m' lt => prior m' lt.le).clu.trans count
  obtain ⟨r,row,valid,ok,-⟩ := prior m le_rfl c hc
  have run := slot_took n h hc (half_op yes) (at_slot h v t (wins t) hc fun m' lt => prior m' lt.le) valid
  rw [spot] at run
  obtain ⟨_,mt,w,eq,_⟩ := Shape.cluWait ok (show Took _ _ .cluWait r _ from run)
  rw [clu] at eq
  have occ : ownAt runs t m 2 0 = some (.acc ⟨[((ℓ.prog program).env t).round 2],
      .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog program).env t).cluSize)) w⟩) := by rw [ownAt,row,eq]; rfl
  obtain ⟨b,hb⟩ := R.whole t m hm _ _ _ occ
  have eb := v.index.own hb row (by simpa [ownAt,row] using occ)
  let P := ℓ.prog program
  let word := (P.env t).round 2
  let peers := Finset.univ.filter fun y => P.clu (P.cta y) = P.clu (P.cta t)
  have tag (e) (he : G.Arrival word e) : ∃ y ∈ peers, G.thOf e = some y ∧ ∃ i r, v.name e = .own y i 2 0 ∧ (runs y)[i]? = some r ∧
      G.obj e ∧ (r.own[2]?).isSome ∧ ((v.run y).st i).clu = 4 ∧ ((v.run y).st (i+1)).clu = 5 := by
    obtain ⟨y,q,k,sem,w,ev⟩ := he
    obtain ⟨i,j,rfl,na,own⟩ := Prog.own_name v.index.atName ev
    obtain ⟨r,rec,slot⟩ := Option.bind_eq_some_iff.mp own
    rcases (v.run y).step rec with step | ⟨_,rfl,_⟩
    swap; · simp at slot
    have atWord := (Cluster.round_record (m := 2) (c := P.clu (P.cta t)) step).1 (k := k) (j := j) slot (List.mem_singleton_self _)
    rcases atWord.2 with ⟨o,_,eq,rfl,rfl,clu',peer,g,line⟩ | ⟨_,_,_,bad⟩
    swap; · cases bad
    have own2 : (r.own[2]?).isSome := by
      cases h2 : r.own[2]? with
      | none => rw [h2] at slot; cases slot
      | some _ => rfl
    have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; cases own2
    have took : Took ((ℓ.prog program).env y) ((v.run y).st i) (.cluArrive o) r ((v.run y).st (i+1)) := by
      unfold Valid at step
      rw [show ((ℓ.prog program).env y).code[((v.run y).st i).pc]? = some (g,.cluArrive o) from line] at step
      rcases post_of_step step with yes | ⟨_,no,_⟩
      · exact yes.2
      · exact (ne no).elim
    refine ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,peer⟩,by simp [Exec.thOf,ev],i,r,na,rec,?_,own2,clu',?_⟩
    · rw [Exec.obj,Exec.acc?,ev]; rfl
    · rw [arrived_clu took own2,clu']
  have size : (P.env t).cluSize = peers.card := (ℓ.prog_launch program h.admits t).2.1
  have count' : G.Counted word := Cluster.counted v.issued v.index.part.events _ _
  obtain ⟨e,arr,th,_⟩ := count'.reunion v.admitted (Exec.Counted.finite v.index.part.events word) peers size.ge
    (fun a ha => by obtain ⟨y,hy,atY,_⟩ := tag a ha; exact ⟨y,hy,atY⟩)
    (by
      intro e he f hf eq
      obtain ⟨y,_,ty,i,r,ny,row,_,_,c4,c5⟩ := tag e he
      obtain ⟨y',_,ty',i',r',ny',row',_,_,c4',c5'⟩ := tag f hf
      obtain rfl := Option.some.inj (ty.symm.trans (eq.trans ty'))
      have li := (List.getElem?_eq_some_iff.mp row).1
      have li' := (List.getElem?_eq_some_iff.mp row').1
      have : i = i' := by
        rcases Nat.lt_trichotomy i i' with lt | eq | gt
        · have := clu_mono (v.run y) (show i+1 ≤ i' from lt) li'.le; omega
        · exact eq
        · have := clu_mono (v.run y) (show i'+1 ≤ i from gt) li.le; omega
      subst this
      exact v.index.inj (ny.trans ny'.symm)) eb s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.clu_same same⟩)
  obtain ⟨y,_,ty,i,r',na,row',obj,own2,c4,c5⟩ := tag e arr
  obtain rfl := Option.some.inj (ty.symm.trans th)
  have le : i ≤ live y := (R.near e y i (by rw [na]; rfl)).resolve_right fun x => x.2 obj
  by_contra! far
  obtain ⟨_,four⟩ := half_here (i := 4) rfl hk there
  have lk := (List.getElem?_eq_some_iff.mp hk).1
  have pre : ∀ m' < i, ∀ b : Slot, (tape y (wins y))[m']? = some b → b.Good (v.run y) m' := fun m' lt b hb => by
    refine R.early n h won steps fetch y m' b (by omega) (.inl ?_) hb
    have := (sorted_index (tape_sorted y (wins y)) hb hk).1.mpr (by omega)
    rw [there] at this
    refine Spot.trans this ?_
    unfold loads; rw [Spot.lt_def]; split <;> simp
  obtain ⟨b,hb⟩ : ∃ b, (tape y (wins y))[i]? = some b := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have clu' := (holds' (by omega) pre).clu
  have valid' : Valid ((ℓ.prog program).env y) ((v.run y).st i) r' ((v.run y).st (i+1)) := by
    rcases (v.run y).step row' with ok | ⟨_,rfl,_⟩
    · exact ok
    · cases own2
  have fine : ((v.run y).st (i+1)).fault = false := by
    cases bad : ((v.run y).st (i+1)).fault with
    | false => rfl
    | true => rw [fault_state valid' bad] at c5; change ((v.run y).st i).clu = 5 at c5; omega
  rcases (at_slot h v y (wins y) hb pre).steps valid' with ⟨_,_,rfl⟩ | ⟨o,ho,run'⟩
  · cases own2
  have pl : plain o := by
    rcases tape_call n h (List.mem_of_getElem? hb) with no | yes
    · simp [Slot.call,no] at ho
    · rw [yes] at ho; cases ho; exact call_plain ..
  have up := (keeps pl run').2.1 fine
  rw [call_half ho] at up
  have next := rounds_succ hb
  have mono : rounds (tape y (wins y)) (i+1) ≤ rounds (tape y (wins y)) k := by
    unfold rounds
    exact List.Sublist.countP_le (List.take_sublist_take_left (by omega))
  omega

end Lachesis.Fp4
