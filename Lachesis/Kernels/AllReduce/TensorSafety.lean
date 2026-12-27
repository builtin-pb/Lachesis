import Kernels.AllReduce.TensorStore

/-! # The lifetime of a tensor byte

Calls containing the same byte on a rank are strictly ordered except
for reads of a single call. The contract supplies an initial value or a
preceding call writing the byte. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
variable {i j r m b o n : ℕ} {x y : Arr} {e f : H.E}

theorem TensorRead.given (h : H.TensorRead j r x o n e) (he : H.X.In e (byte m b)) :
    (S.init m b).isSome ∨ ∃ i < j, Covers C i r m b := by
  obtain ⟨hx,_,a⟩ := h.facts
  obtain ⟨rfl,_,hb⟩ := a.contains he
  rcases H.contract.given _ _ a.rows r a.rank x hx b (hb.trans_le a.size) with h|⟨i,k,y,lt,hk,hy,p,s⟩
  · exact .inl h
  · exact .inr ⟨i,lt,k,y,hk,hy,p,s⟩

namespace Tensors
variable (B : H.Tensors)

theorem distinct {d : ℕ} (s : B.store i r y d f) (h : H.TensorRead j r x o n e)
    (hf : H.X.In f (byte m b)) (he : H.X.In e (byte m b)) : i ≠ j := by
  rintro rfl
  obtain ⟨hy,p,_⟩ := B.facts s
  obtain ⟨hx,_,q⟩ := h.facts
  obtain rfl := p.same_arr q hf he
  rcases hy with rfl|rfl <;> simp [Arr.Read] at hx

include B in
theorem ordered (hm : 16 ≤ m) (hw : H.X.Writes f) (hmem : H.X.IsMemOp e)
    (hi : ¬H.X.IsInit f) (hn : ¬H.X.IsInit e) (hne : f ≠ e)
    (hf : H.X.In f (byte m b)) (he : H.X.In e (byte m b)) :
    H.X.Cause f e ∨ H.X.Cause e f := by
  obtain ⟨i,q,y,d,s⟩ := B.writes hm hw hi hf
  have p := (B.facts s).2.1
  rcases hmem with hr|hr
  · obtain ⟨j,r,x,o,n,h⟩ := B.reads hm hr he
    have a := h.facts.2.2
    obtain rfl := p.same_rank a hf he
    rcases (B.distinct s h hf he).lt_or_gt with lt|lt
    · exact .inl (TensorAt.ordered B.released p a hf he lt)
    · exact .inr (TensorAt.ordered B.released a p he hf lt)
  · obtain ⟨j,r,x,u,h⟩ := B.writes hm hr hn he
    have a := (B.facts h).2.1
    obtain rfl := p.same_rank a hf he
    rcases lt_trichotomy i j with lt|rfl|lt
    · exact .inl (TensorAt.ordered B.released p a hf he lt)
    · exact (hne (B.same s h hf he)).elim
    · exact .inr (TensorAt.ordered B.released a p he hf lt)

theorem earlier (h : H.TensorRead j r x o n e) (he : H.X.In e (byte m b))
    (lt : i < j) (hc : Covers C i r m b) :
    ∃ y f, B.store i r y (b/8) f ∧ H.X.In f (byte m b) ∧ f ≠ e ∧ H.X.Cause f e := by
  have a := h.facts.2.2
  obtain ⟨y,f,s,hf⟩ := B.available a.rank hc (fun _ idx => TensorAt.earlier_exit B.released a idx lt)
  have p := (B.facts s).2.1
  have ne : f ≠ e := by
    obtain ⟨t,ht,ti,_⟩ := p.thread
    obtain ⟨u,hu,uj,_⟩ := a.thread
    exact H.prior_ne ht hu (by omega)
  exact ⟨y,f,s,hf,ne,TensorAt.ordered B.released p a hf he lt⟩

theorem initial {v : Fin 256} (hi : H.X.IsInit f) (hf : H.X.In f (byte m b)) (hv : S.init m b = some v) :
    H.X.fp f = [byte m b] ∧ H.X.wv f = .num v.val := by
  obtain ⟨l,u,ev⟩ := hi
  rw [In,fp,ev] at hf
  obtain rfl : byte m b = l := List.mem_singleton.mp hf
  rw [fp,ev,wv,ev,H.graph.initial_value ev]
  simp only [byte,Launches.prog,hv,and_self]

include B in
theorem safe (hm : 16 ≤ m) (b : ℕ) :
    ¬H.X.RaceAt (byte m b) ∧ H.X.FedAt (byte m b) := by
  constructor
  · rintro ⟨f,e,hw,hmem,hi,hn,hf,he,hu,ha,h₁,h₂,_⟩
    rcases B.ordered hm hw hmem hi hn (ne_of_conflict hw hi hu ha) hf he with h|h
    · exact h₁ h
    · exact h₂ h
  · intro e f hr _ _ he hw hf
    by_cases ini : H.X.IsInit f
    · obtain ⟨j,r,x,o,n,h⟩ := B.reads hm hr he
      rcases h.given he with hi|⟨i,lt,hc⟩
      · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hi
        exact .inl ⟨_,(initial ini hf hv).2⟩
      · obtain ⟨y,a,s,ha,ne,prior⟩ := B.earlier h he lt hc
        obtain ⟨_,_,hw',ni,_⟩ := B.facts s
        exact .inr (.inr ⟨a,hw',ha,H.ok.wf.co_init f a ini hw' ⟨_,hf,ha⟩
          (by rintro rfl; exact ni ini),ne,prior⟩)
    obtain ⟨_,_,_,_,s⟩ := B.writes hm hw ini hf
    exact .inl (B.facts s).2.2.2.2.2

end Tensors
end Lachesis.AllReduce.History
