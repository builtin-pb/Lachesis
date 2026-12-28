import Kernels.FA4SplitContext.PreparePair

/-! # The read of the total can only return the scheduler work

The barrier gives a causal path from lane zero's atomic to the read.
Coherence then excludes both the initial value and the overwritten
zero. This completes the scheduler simulation on an arbitrary frame. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j : Nat} {d e : H.E} {v : Val}

theorem increment_value (F : Frame H) (ht : t.1.val = 0)
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨scratch,increment c.work v⟩)) :
    H.X.wv e = .num c.work := by
  have fit : c.work < 2^32 := H.contract.work_bounds.2.trans_lt (by decide)
  rw [wv,acc?,he,reset_value F ht he]
  change Val.num (AluOp.apply (.add 32) [0,c.work] % 2^32) = _
  rw [a_add,Nat.zero_add,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt fit]

theorem sum_read (F : Frame H) (ht : t.1.val = 0)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨scratch,.read .weak .ret v⟩))
    (read : (H.runs t)[i]? = some ⟨[[.acc ⟨scratch,.read .weak .ret v⟩]],[]⟩) :
    v = .num c.work := by
  obtain ⟨u,hu,lead⟩ := zero_in H ht
  obtain ⟨w,j,y,hw,cause⟩ := posted F ht hu lead ev read
  obtain ⟨d,k,hd,ne,before,only⟩ := prior F hu hw
  have wr : H.X.Writes w := by rw [Writes,acc?,hw]; rfl
  have zero : H.X.Writes d := by rw [Writes,acc?,hd]; rfl
  have rd : H.X.Reads e := by rw [Reads,acc?,ev]; rfl
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,ev]; rfl
  have diff : w ≠ e := by
    rintro rfl
    have bad := hw.symm.trans ev
    simp [increment] at bad
  rw [← rv]
  apply Router.from_words H.ok rd (scratch_fp ev) (scratch_bits H)
    (show c.work < 2^32 from H.contract.work_bounds.2.trans_lt (by decide))
  intro b l rf
  obtain ⟨wb,_,hb,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,scratch_fp ev] at hr
  have here : H.X.In w l := by rwa [In,scratch_fp hw]
  have ni : ¬H.X.IsInit b := fun init =>
    H.ok.no_read_init rf init wr here (not_init_own hw) diff cause
  rcases only b l hr wb ni hb with rfl|rfl
  · exact (H.ok.no_read_overwritten rf wr here ne.symm diff cause
      (H.ok.co_of_cause zero wr ⟨l,hb,here⟩ ne before)).elim
  exact ⟨scratch_fp hw,increment_value F hu hw⟩

theorem inputs (F : Frame H) : Inputs H 11 := by
  refine ⟨fun _ => (prefixes F).q (by decide),fun _ => (prefixes F).k (by decide),?_⟩
  rintro _ t ht i m r hr ⟨v,rfl⟩ vis
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  rw [sum_read F ht ev hr]; rfl

end Lachesis.FA4SplitContext.Prepare
#print axioms Lachesis.FA4SplitContext.Prepare.inputs
