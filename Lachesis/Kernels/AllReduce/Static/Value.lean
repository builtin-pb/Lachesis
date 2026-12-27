import Kernels.AllReduce.Static.Safety
import Proofs.Kit.Step

/-! # The input of the second butterfly -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)
    {t u : S.Thread} {ht : 8 ≤ t.1.val%16} {hu : 8 ≤ u.1.val%16} {a e : H.E}

include aligned K in
private theorem fetch_value (s : WarpStore N t ht a) (r : WarpFetch N u hu e)
    (fp : H.X.fp a = H.X.fp e) (prior : H.X.Cause a e) :
    (N u hu).partials.get 0 = (N t ht).W 294 := by
  have fit : (N t ht).W 294 < 2^32 := by
    rw [← (N t ht).middle 294 (by decide) (by decide)]
    exact AluOp.gives_f32_lt (N t ht).data.first.add1
  have eight (l) (hl : l ∈ H.X.fp e) : (H.X.space l).bits = 8 := by
    rw [r.fp,sharedBytes.mem] at hl
    obtain ⟨i,_,rfl⟩ := hl
    rw [H.graph.space]
    simp only [Launches.prog,Option.bind_some,List.getElem?_eq_getElem u.1.isLt,Option.elim_some]
    rfl
  have len : (H.X.fp e).length = 4 := by rw [r.fp]; rfl
  have eq := H.ok.rv_eq r.read (static_rf P aligned K N s r fp prior) fp
    (.inr ⟨_,8,s.value,eight,by rw [len]; exact Nat.mod_lt _ (by decide : 0 < 2^32)⟩)
  have val : H.X.rv e = (N u hu).partials.told.own 0 := by rw [rv,acc?,r.2]; rfl
  rw [val,s.value,Nat.mod_eq_of_lt fit] at eq
  rw [VectorRead.get,reply,eq,Val.loaded]
  exact Nat.mod_eq_of_lt fit

include aligned in
private theorem fetch_exit {q k} (exit : H.X.ev e = .own u q k .exit)
    (hl : u.2.2.val%32 < 28) : ∃ w, WarpFetch N u hu w := by
  obtain ⟨i,_,rfl,_⟩ := H.own exit
  have endAt := (P u).exit_at_end (aligned u) exit ((N u hu).front.join (N u hu).back)
  have lt : Norm.atSync u.2.2.val ((N u hu).saveAt+61+15)+8 < i := by
    unfold Norm.afterGrid Norm.gridAt Norm.afterWarp Norm.afterSync at endAt
    split_ifs at endAt <;> omega
  obtain ⟨w,hw⟩ := (P u).earlier (aligned u) exit ((N u hu).fetch_record hl)
    (b:=0) ⟨0,rfl⟩ (.inl lt)
  exact ⟨w,hl,hw⟩

include aligned K in
theorem subtotal (complete : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)
    {j n row r : Nat} (_rowAt : C.rows[j]? = some n) (_lt : row < n) (_hr : r < 8)
    (U : Nat → Nat → Nat)
    (at_ : ∀ i < 896, ∃ (t : S.Thread) (hn : 8 ≤ t.1.val%16),
      t.1.val = norm j r ∧ t.2.1.val = row ∧ t.2.2.val = i ∧ U i = (N t hn).R) :
    ∀ i < 896, U i 301 = if i%32 < 28 then U (32*(i%32)) 294 else 0 := by
  intro i hi
  obtain ⟨u,hu,id,row',lane,eq⟩ := at_ i hi
  rw [eq,(N u hu).middle 301 (by decide) (by decide),(N u hu).shared,show u.2.2.val%32 = i%32 by omega]
  split
  next hl =>
    obtain ⟨_,_,_,exit⟩ := complete u
    obtain ⟨_,f⟩ := fetch_exit P aligned N (hu:=hu) exit (by rwa [lane])
    obtain ⟨t,ht,_,hk,hc,hx,s,fp,cause⟩ := f.prior aligned K
    obtain ⟨v,_,id',row'',lane',eq'⟩ := at_ (32*(i%32)) (by omega)
    obtain rfl := thread_ext (t:=t) (u:=v) (by omega) (by omega) (by omega)
    rw [eq',(N t ht).middle 294 (by decide) (by decide)]
    exact fetch_value P aligned K N s f fp cause
  rfl

end Lachesis.AllReduce.History
#print axioms Lachesis.AllReduce.History.subtotal
