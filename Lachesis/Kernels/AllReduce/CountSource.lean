import Kernels.AllReduce.CountApart

/-! # Excluding accesses from other records

The heap index is local to a launch. None of the eight buffers nor any of the eight extra mappings have memory numbers in the range of the controls. Neither do the five tensors. This leaves allocation eight. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C) {κ : Fin S.launches.length}
    {r b a : Nat} {ls : List Location}

include H in
private theorem memory (hr : r < 8) (ha : a ≠ 8) (lt : a < 22) :
    S.launches[κ].memory a ≠ 8+r := by
  have h := H.contract.call κ
  have g := H.admits κ
  by_cases small : a < 8
  · rw [(h.buffers_at g small).memory]; omega
  by_cases large : 14 ≤ a
  · have mm := h.multicast.2 (a-14) (by omega)
    rw [h.length,show 14+(a-14) = a by omega] at mm
    rw [mm]; omega
  obtain ⟨x,eq⟩ : ∃ x : Arr, 9+x.nth = a := by
    obtain rfl|rfl|rfl|rfl|rfl : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
    · exact ⟨.shard,rfl⟩
    · exact ⟨.residual,rfl⟩
    · exact ⟨.gamma,rfl⟩
    · exact ⟨.output,rfl⟩
    · exact ⟨.prenormed,rfl⟩
  have hj := (List.getElem?_eq_some_iff.mp (H.contract.row_at κ)).1
  have bound := ((H.contract.tensors (κ.val/16) hj (κ.val%8) (by omega)).1 x).1
  rw [← eq,(h.tensor_at g x).memory]
  omega

include H in
theorem off_words (hr : r < 8) (off : offWords κ.val ls) :
    (none,Loc.heap (8+r) b) ∉ ls.map (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte := by
  intro h
  obtain ⟨⟨o,l⟩,hl,eq⟩ := List.mem_map.mp h
  by_cases other : ∀ a b, l ≠ Loc.heap a b
  · rw [Launches.byte_own other] at eq
    exact other _ _ (Prod.mk.inj eq).2
  push Not at other
  obtain ⟨a,z,rfl⟩ := other
  obtain ⟨rfl,ha,lt⟩ := off _ _ _ hl
  rw [Launches.byte_heap (List.getElem?_eq_getElem κ.isLt)] at eq
  exact H.memory hr ha lt (Loc.heap.inj (Prod.mk.inj eq).2).1

/-- Own access or unit access of the given record. Retain the issue and the unit reference renaming. -/
def Source (x : H.E) (t : S.Thread) (i : Nat) (rc : Record) : Prop :=
  (∃ k stage a, rc.own[k]? = some stage ∧ Ev.acc a ∈ stage ∧ H.X.ev x = .own t (t,i) k (.acc a)) ∨
  (∃ unit a y, ∃ b : Access Location H.E .unit, ∃ u : Nat,
    rc.unit[u]? = some unit ∧ a ∈ unit ∧ H.X.ev x = .unit y b ∧
    (∀ e, (rc.own[0]?).bind (·[u]?) = some e → H.X.ev y = .own t (t,i) 0 e) ∧
    b.fp = a.fp ∧ ∃ f : H.E → Name S.Thread Location, b.op.mapR f = a.op.mapR (.unit t i u))

namespace Source
variable {H : History S C} {x : H.E} {t : S.Thread} {i : Nat} {rc : Record}

theorem forbid {all : Bool} (src : H.Source x t i rc) (off : apartWords t.1.val all rc)
    (hr : r < 8) (act : all ∨ H.X.Writes x) (hl : H.X.In x (none,.heap (8+r) b)) : False := by
  unfold In at hl
  rcases src with ⟨k,stage,⟨ls,op⟩,hk,hx,ev⟩ | ⟨unit,a,y,w,u,hu,ha,ev,_,fp,f,op⟩
  · rw [fp_own ev] at hl
    apply H.off_words (κ := t.1) hr (off.1 _ (List.mem_of_getElem? hk) _ hx ?_) hl
    exact act.imp_right fun h => by cases op <;> simp [Writes,acc?,ev,Op.mapR,Op.writes] at h ⊢
  · rw [fp_unit ev,fp] at hl
    apply H.off_words (κ := t.1) hr (off.2 _ (List.mem_of_getElem? hu) _ ha ?_) hl
    have rename {R R' : Type} (f : R → R') (o : Op R .unit) : (o.mapR f).writes = o.writes := by
      cases o <;> rfl
    refine act.imp_right fun h => ?_
    rw [← rename (.unit t i u : Nat → Name S.Thread Location),← op,rename]
    simpa [Writes,acc?,ev] using h

end Source

namespace Control
variable {H : History S C} (A : H.Control) {x : H.E}

theorem source (hx : H.X.IsMemOp x) (no : ¬H.X.IsInit x) :
    ∃ t i, i < (A.path t).cut ∧ (∃ y k e, H.X.ev y = .own t (t,i) k e) ∧ H.Source x t i ((A.path t).recd i) := by
  cases ev : H.X.ev x with
  | init => exact (no ⟨_,_,ev⟩).elim
  | own t q k e =>
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    have lt := (A.path t).seen (A.aligned t) ev
    obtain ⟨j,hj⟩ := (A.path t).own (A.aligned t) ev
    obtain ⟨stage,hk,mem⟩ := Option.bind_eq_some_iff.mp hj
    cases e <;> simp [IsMemOp,Exec.Reads,Writes,acc?,ev] at hx
    exact ⟨t,i,lt,⟨_,_,_,ev⟩,.inl ⟨_,_,_,hk,List.mem_of_getElem? mem,ev⟩⟩
  | unit y w =>
    obtain ⟨name,_,_,hn,_⟩ := H.graph
    obtain ⟨t,i,u,j,rc,a,_,hr,hu,hy,eq⟩ := Prog.unit_name hn ev
    have issue : ∃ e, ownAt H.runs t i 0 u = some e := by
      have hm := hn y
      rw [hy,Prog.evAt] at hm
      exact (Option.map_eq_some_iff.mp hm).imp (fun _ h => h.1)
    obtain ⟨e,he⟩ := issue
    have lt := (A.path t).seen (A.aligned t) (Prog.ev_own hn hy he)
    have same := Option.some.inj (((A.path t).agree _ lt).symm.trans hr)
    subst rc
    obtain ⟨unit,hk,hj⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨fp,op⟩ := Access.mk.inj eq
    refine ⟨t,i,lt,⟨_,_,_,Prog.ev_own hn hy he⟩,.inr ⟨_,_,_,_,_,hk,List.mem_of_getElem? hj,ev,?_,fp,name,op⟩⟩
    exact fun z hz => Prog.ev_own hn hy (by rw [ownAt,hr]; exact hz)

theorem site (hx : H.X.IsMemOp x) (no : ¬H.X.IsInit x)
    (hr : r < 8) (act : A.located ∨ H.X.Writes x) (hl : H.X.In x (none,.heap (8+r) b)) :
    ∃ t i, i < (A.path t).cut ∧ wordSite (S := S) C t (A.grid t) i ∧ H.Source x t i ((A.path t).recd i) := by
  obtain ⟨t,i,lt,live,src⟩ := A.source hx no
  refine ⟨t,i,lt,?_,src⟩
  by_contra miss
  rcases act with h|h
  · exact src.forbid (h t i lt miss live) hr (.inl rfl) hl
  · exact src.forbid (A.other t i lt miss) hr (.inr h) hl

end Control
end Lachesis.AllReduce.History
