import Kernels.AllReduce.OrderHang
import Kernels.AllReduce.Prefix

/-! # A refused meeting cannot have started at a stall

A refusal has just two stages, the offer and a failure. No blocking access or grid wait can intervene. If the offer was done, the failure would have had to be done too. -/

namespace Lachesis.AllReduce.Stall
open Front Exec
variable {S : Launches} {C : Calls} (σ : Stall S C) {t : S.Thread}

private theorem prior_refusal {i l x ins m f}
    (record : (σ.runs t)[i]? = some (refused l x ins))
    (hm : σ.X.ev m = .own t (t,i) 0 (.meet l x ins))
    (hf : σ.X.ev f = .own t (t,i) 1 .fail)
    {b} (before : b = f ∨ σ.X.po b f) :
    σ.X.po b m ∨ b = f ∨ σ.X.ev b = .own t (t,i) 0 (.meet l x ins) := by
  rcases before with eq | ⟨u,q,r,k,k',y,z,hb,hf',ord⟩
  · exact .inr (.inl eq)
  rw [hf] at hf'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Event.own.inj hf'
  rcases ord with lt | ⟨rfl,lt⟩
  · exact .inl ⟨_,_,_,_,_,_,_,hb,hm,.inl lt⟩
  obtain rfl : k = 0 := by omega
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨n,j,eq,_,at_⟩ := Prog.own_name hn hb
  obtain rfl : n = i := (Prod.mk.inj eq).2.symm
  rw [ownAt,record] at at_
  cases j <;> simp [refused] at at_
  subst y
  exact .inr (.inr hb)

theorem aligned (P : σ.H.Prefix t) : P.Aligned := by
  rintro l x ins record ⟨m,hm⟩
  have em := σ.hp.own_iff.mp hm
  have meet : σ.X.IsThread m.val := ⟨_,_,_,_,em⟩
  have held := σ.hang.2.1.1.1 _ meet m.property
  have incta : σ.R (σ.X.clu (σ.X.cta t)) := by simpa [cluOf,ctaOf_own em] using held
  have hr : (σ.runs t)[P.cut]? = some (refused l x ins) := record
  obtain ⟨f,hf⟩ := σ.hx.own_event (t := t) (i := P.cut) (k := 1) (j := 0) (x := .fail)
    (by rw [ownAt,hr]; rfl)
  have thread : σ.X.IsThread f := ⟨_,_,_,_,hf⟩
  have miss : ¬σ.D f := fun d => σ.clean ⟨⟨f,d⟩,_,_,_,σ.hp.own_iff.mpr hf⟩
  rcases (σ.hang.2.1.2 f thread).mp miss with ⟨_,b,hw,lt⟩|⟨u,hu,back⟩
  · have block := hw.2.1
    rcases σ.prior_refusal hr em hf lt with h|rfl|eb
    · exact hw.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ m.property h)
    · simp [blocks,acc?,hf] at block
    · simp [blocks,acc?,eb] at block
  · obtain rfl : t = u := by simpa [thOf,hf] using hu
    obtain ⟨held,w,v,wait,pending,lt⟩ := back.resolve_right fun h => h.1 incta
    rcases σ.prior_refusal hr em hf lt with h|rfl|ew
    · exact (σ.hang.2.1.2 m.val meet).mpr
        (.inr ⟨_,by simp [thOf,em],.inl ⟨held,w,v,wait,pending,.inr h⟩⟩) m.property
    · simp [WaitsFor,IsStart,hf] at wait
    · simp [WaitsFor,IsStart,ew] at wait

variable {b : σ.E} {i k : Nat} {x : Ev (Option Nat × Loc)}

/-- Even the pending event belongs to the path. The first event which
would put a thread beyond its cut is never a blocking one. -/
theorem wait_seen (P : σ.H.Prefix t) (pending : σ.X.WaitsAt σ.D b)
    (hb : σ.X.ev b = .own t (t,i) k x) : i < P.cut := by
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨m,j,eq,_,hx⟩ := Prog.own_name hn hb
  obtain rfl : i = m := (Prod.mk.inj eq).2
  by_contra! le
  have first {y} (h : ownAt σ.runs t P.cut 0 0 = some y)
      (single : ∀ j, ownAt σ.runs t P.cut 0 j = some x → x = y) :
      σ.X.ev b = .own t (t,P.cut) 0 y := by
    by_cases lt : P.cut < i ∨ P.cut = i ∧ 0 < k
    · obtain ⟨e,he⟩ := σ.before_wait pending hb lt h
      exact (Nat.lt_irrefl _ (P.seen (σ.aligned P) he)).elim
    obtain rfl : i = P.cut := by omega
    obtain rfl : k = 0 := by omega
    obtain rfl := single j hx
    exact hb
  obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp hx
  have here := List.getElem?_eq_getElem (le.trans_lt (List.getElem?_eq_some_iff.mp hr).1)
  have bad := P.short _ here
  have block := pending.2.1
  rw [Follows,Supplied] at bad
  rcases not_and_or.mp bad with wrong|refusal
  · push Not at wrong
    obtain ⟨o,n,v,_,eq,_⟩ := wrong
    have h : (σ.runs t)[P.cut]? = some (argumentRead (S := S) t.1 o n v) :=
      here.trans (congrArg some eq)
    have f := first (y := .acc ⟨paramBytes (S := S) t.1 o n,.read .weak .ret v⟩)
      (by rw [ownAt,h]; rfl) (by rintro (_|j) <;> simp [ownAt,h,argumentRead]; exact Eq.symm)
    simp [blocks,acc?,f,Op.blocks] at block
  · push Not at refusal
    obtain ⟨l,u,ins,eq⟩ := refusal
    have h : (σ.runs t)[P.cut]? = some (refused l u ins) := here.trans (congrArg some eq)
    have f := first (y := .meet l u ins)
      (by rw [ownAt,h]; rfl) (by rintro (_|j) <;> simp [ownAt,h,refused]; exact Eq.symm)
    simp [blocks,acc?,f] at block

theorem wait_own (P : σ.H.Prefix t) (pending : σ.X.WaitsAt σ.D b)
    (hb : σ.X.ev b = .own t (t,i) k x) :
    ∃ j : Nat, ((P.recd i).own[k]?).bind (·[j]?) = some x := by
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨m,j,eq,_,hx⟩ := Prog.own_name hn hb
  obtain rfl : i = m := (Prod.mk.inj eq).2
  have agree : (σ.runs t)[i]? = some (P.recd i) := P.agree _ (σ.wait_seen P pending hb)
  exact ⟨j,by simpa [ownAt,agree] using hx⟩

end Lachesis.AllReduce.Stall
#print axioms Lachesis.AllReduce.Stall.aligned
