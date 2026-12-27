import Kernels.DeepSeekRouter.Origin
import Proofs.Kit.Facts

/-! # Reading a previously written word

The producer reads words in its own temporary and in three shared
arrays. The cluster reads broadcast sums, ranks and tickets. First
exclude an initialization by exhibiting an ordered store. The sources
at all bytes must then give the intended value. -/

namespace Lachesis.Router
open Front Exec

section
variable {I : Ids} {E : Type} {X : Exec I E} {r : E} {ls : List I.Loc} {v : Nat}

theorem from_words (h : X.Admitted) (hr : X.Reads r) (fp : X.fp r = ls)
    (sp : ∀ l ∈ ls, (X.space l).bits = 8) (size : v < 2^(8*ls.length))
    (all : ∀ w l, X.rf w l r → X.fp w = ls ∧ X.wv w = .num v) :
    X.rv r = .num v := by
  rcases h.wf.rv_wf _ hr with ⟨_,w,l,rf,eq⟩|⟨⟨n,eq,lt⟩,part⟩
  · exact eq.trans (all w l rf).2
  rw [fp,width_sum sp] at lt
  rw [eq]
  refine congrArg Val.num (num_eq_of_parts (k := 8) lt size ?_)
  intro i hi
  have hl : X.In r ls[i] := by rw [In,fp]; exact List.getElem_mem hi
  obtain ⟨w,rf⟩ := h.wf.rf_total _ _ hr hl
  obtain ⟨fw,ww⟩ := all w _ rf
  have byte := sp _ (List.getElem_mem hi)
  have get := List.getElem?_eq_getElem hi
  have hh := (part w _ rf).2 i i (bits v (8*i) 8) (by rwa [fp]) (by rwa [fw])
    (by rw [ww,byte,Val.part])
  rw [eq,byte,Val.part,Option.some.injEq] at hh
  exact hh
end

namespace History
variable {g : Gate} {S : Launches} {A B : Launched} (H : History g S A B)
    {t : S.Thread} {e f : H.E} {i k : Nat} {x y z : Ev Location}

theorem writer (nw : ¬H.X.IsInit e) (wr : H.X.Writes e) :
    ∃ t : S.Thread, ∃ i k a, H.X.ev e = .own t (t,i) k (.acc a) := by
  cases he : H.X.ev e with
  | init => exact (nw ⟨_,_,he⟩).elim
  | unit u a =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,q,r,x,_,hr,hx,-⟩ := Prog.unit_name hn he
    rw [H.noUnits u n r hr] at hx; simp at hx
  | own t q k x =>
    obtain ⟨i,j,rfl,_⟩ := H.own he
    cases x <;> try (simp [Writes,acc?,he] at wr; done)
    exact ⟨t,i,k,_,rfl⟩

theorem same_event (he : H.X.ev e = .own t (t,i) k x) (hf : H.X.ev f = .own t (t,i) k y)
    (rec : ∃ r, (H.runs t)[i]? = some r ∧ r.own[k]? = some [z]) : e = f := by
  obtain ⟨r,hr,hk⟩ := rec
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e z} (he : H.X.ev e = .own t (t,i) k z) : name e = .own t i k 0 := by
    obtain ⟨m,j,eq,hname,ho⟩ := Prog.own_name hn he
    obtain rfl : i = m := (Prod.mk.inj eq).2
    rw [ownAt,hr,Option.bind_some,hk] at ho
    cases j
    · exact hname
    · simp at ho
  exact inj ((one he).trans (one hf).symm)

theorem own_at (he : H.X.ev e = .own t (t,i) k x) :
    ∃ j, ownAt H.runs t i k j = some x := by
  obtain ⟨m,j,eq,h⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj eq).2
  exact ⟨j,h⟩

theorem own_space (κ : Fin S.launches.length) {v : Loc} (other : ∀ a b, v ≠ .heap a b) :
    H.X.space (some κ.val,v) = S.launches[κ].d.V.spaceOf v := by
  have h := Launches.space_byte κ v
  rw [Launches.byte_word κ other] at h
  rw [H.graph.space]
  exact h

end History
end Lachesis.Router
