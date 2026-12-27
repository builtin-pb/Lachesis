import Kernels.AllReduce.TensorSafety
import Kernels.AllReduce.Ring.Initial

/-! # The most recent writing call is the source at each byte

Read-from is bytewise. A single 16-byte copy can be supplied by two
different stores, so we apply coherence and the value rule per byte. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
variable {i j r b o n : ℕ} {x : Arr} {e f : H.E}

namespace Tensors
variable (B : H.Tensors)

include B in
theorem source (h : H.TensorRead j r x o n e)
    (rf : H.X.rf f (byte (C.tensor j r x) b) e) :
    ∃ u, At H.X f (byte (C.tensor j r x) b) u ∧ Finds S C H.X j r x b u := by
  obtain ⟨hw,_,hf,he⟩ := H.ok.wf.rf_wf _ _ _ rf
  have a := h.facts.2.2
  by_cases ini : H.X.IsInit f
  · have last (i) (lt : i < j) (hc : Covers C i r (C.tensor j r x) b) : False := by
      obtain ⟨y,d,s,hd,ne,prior⟩ := B.earlier h he lt hc
      obtain ⟨_,_,hw',ni,_⟩ := B.facts s
      exact H.ok.no_read_init rf ini hw' hd ni ne prior
    rcases h.given he with hi|⟨i,lt,hc⟩
    · obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hi
      obtain ⟨fp,hv⟩ := initial ini hf hu
      refine ⟨u.val,⟨0,u.val,by rw [fp]; rfl,hv,?_⟩,.inr ⟨last,by rw [hu]; rfl⟩⟩
      simp [bits]
    exact (last i lt hc).elim
  obtain ⟨i,q,y,u,s⟩ := B.writes a.memory.1 hw ini hf
  obtain ⟨_,p,_,_,_,v,hv⟩ := B.facts s
  obtain eqr := p.same_rank a hf he; subst q
  have lt : i < j := by
    rcases (B.distinct s h hf he).lt_or_gt with lt|lt
    · exact lt
    · exact (H.ok.not_cause_rf rf (TensorAt.ordered B.released a p he hf lt)).elim
  obtain ⟨hc,st⟩ := B.output s hf
  have last (k) (lo : i < k) (hi : k < j) (cov : Covers C k r (C.tensor j r x) b) : False := by
    obtain ⟨z,d,t,hd,ne,prior⟩ := B.earlier h he hi cov
    obtain ⟨_,p',hw',_,_,_⟩ := B.facts t
    have cause := TensorAt.ordered B.released p p' hf hd lo
    have diff : f ≠ d := by
      obtain ⟨s,hs,si,_⟩ := p.thread
      obtain ⟨t,ht,tk,_⟩ := p'.thread
      exact H.prior_ne hs ht (by omega)
    exact H.ok.no_read_overwritten rf hw' hd diff.symm ne prior
      (H.ok.co_of_cause hw hw' ⟨_,hf,hd⟩ diff cause)
  obtain ⟨l,hl,eq⟩ := List.getElem_of_mem hf
  have atf : At H.X f _ (bits v (8*l) 8) := ⟨l,v,(List.getElem?_eq_getElem hl).trans
    (congrArg some eq),hv,rfl⟩
  exact ⟨_,atf,.inl ⟨i,lt,hc,last,f,st,atf⟩⟩

include B in
theorem read (h : H.TensorRead j r x o n e) :
    ∃ v, H.X.rv e = .num v ∧ v < 2^(8*n) ∧
    ∀ i < n, Finds S C H.X j r x (o+i) (bits v (8*i) 8) := by
  obtain ⟨_,hr,a⟩ := h.facts
  have fp := a.fp
  have src (w l) (rf : H.X.rf w l e) : (H.X.wv w).obj = false := by
    have hl := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    rw [In,fp] at hl
    obtain ⟨i,_,rfl⟩ := globalBytes.mem.mp hl
    obtain ⟨_,⟨_,_,_,hv,_⟩,_⟩ := B.source h (b:=o+i) rf
    rw [hv]; rfl
  obtain ⟨v,hv⟩ := (H.ok.wf.rv_wf _ hr).number src
  have bound := H.ok.rv_num_lt hr hv
  rw [fp,width_sum (globalBytes.eight H.graph),globalBytes.length] at bound
  refine ⟨v,hv,bound,?_⟩
  intro i hi
  let l := byte (C.tensor j r x) (o+i)
  have he : (H.X.fp e)[i]? = some l := by rw [fp]; exact globalBytes.get hi
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total _ l hr (List.mem_of_getElem? he)
  obtain ⟨u,⟨k,y,hw,hy,eq⟩,found⟩ := B.source h (b:=o+i) rf
  have sp : (H.X.space l).bits = 8 := by rw [H.graph.space]; rfl
  rcases H.ok.wf.rv_wf _ hr with ⟨obj,_⟩|⟨_,parts⟩
  · rw [hv] at obj; cases obj
  have got := (parts w l rf).2 i k u he hw (by rw [sp,hy]; exact congrArg some eq)
  rw [hv,sp] at got
  have eu : bits v (8*i) 8 = u := Option.some.inj got
  rwa [eu]

end Tensors
end Lachesis.AllReduce.History
