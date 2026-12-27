import Kernels.MoeDispatch.Exchange.Last

/-! # A waiting rank is answered as soon as the peer has announced -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {I : Ids} {E : Type}

theorem unblocked {G : Exec I E} {D : E → Prop} {X : Exec I {e // D e}}
    {b : E} {t q k fp sem y x}
    (ev : G.ev b = .own t q k (.acc ⟨fp,.read sem (.wait (.cmp .ne 32 true y true)) x⟩))
    (small : y < 2^32) {ls : List I.Loc} (bytes : G.fp b = ls)
    (answer : ∀ v, X.Returns (fun w l => l ∈ ls ∧ X.Writes w ∧ X.In w l ∧
      ∀ u, X.Writes u → X.In u l → ¬X.co w u) ls v → v = .num y) :
    ¬G.Blocked D X b := by
  rintro ⟨_,v,read,fail⟩
  simp only [In,bytes] at read
  rw [answer v read,acc?,ev] at fail
  change some ((Cond.cmp .ne 32 true y true).eval (.num y) == some true) = some false at fail
  rw [compare small small, decide_eq_true rfl] at fail
  contradiction

namespace Flags
variable {S : Launches} {C : Calls} {H : History S C} (F : Flags H) {i s r : Nat} {w : H.E}

theorem pending (hs : s < 8) (hr : r < 8) {t : S.Thread} (idx : t.1.val = grid i r)
    (absent : ∀ q k e, H.X.ev e ≠ .own t q k .exit) (hw : F.sent i s r w) :
    let ls := globalBytes r (offset C.capacity i s) 4
    ∀ v, H.X.Returns (fun p l => l ∈ ls ∧ H.X.Writes p ∧ H.X.In p l ∧
      ∀ u, H.X.Writes u → H.X.In u l → ¬H.X.co p u) ls v → v = .num (tag C.before i) := by
  intro ls v ret
  obtain ⟨write,_,value⟩ := F.post hw
  have fp : H.X.fp w = ls := F.post_fp hr hw
  have last {p l} (hl : l ∈ ls) (wp : H.X.Writes p) (hit : H.X.In p l) : p = w ∨ H.X.co p w :=
    F.last hs hr hw hl wp hit (fun _ hp par => F.latest hs hr idx absent hp par)
  have hit (l) (hl : l ∈ ls) : H.X.In w l := by rwa [In,fp]
  rcases ret with ⟨_,p,l,⟨hl,wp,pl,final⟩,rfl⟩ | ⟨⟨n,rfl,bound⟩,parts⟩
  · rw [(last hl wp pl).resolve_right (final w write (hit _ hl))]
    exact value
  have bytes : ∀ l ∈ ls, (H.X.space l).bits = 8 := AllReduce.globalBytes.eight H.graph
  rw [width_sum bytes] at bound
  refine congrArg Val.num (num_eq_of_parts bound (by rw [show ls.length = 4 by simp [ls]]; exact tag_lt _ _) ?_)
  intro j hj
  have hl := List.getElem_mem hj
  have src := parts w _ ⟨hl,write,hit _ hl,fun p wp pl co => by
    rcases last hl wp pl with rfl | rev
    · exact H.ok.wf.co_irrefl _ co
    exact H.ok.co_cycle co rev⟩
  have width := bytes _ hl
  have get := List.getElem?_eq_getElem hj
  have eq := src.2 j j (bits (tag C.before i) (8*j) 8) get (by rw [fp]; exact get)
    (by rw [value,width,Val.part])
  rw [width,Val.part,Option.some.injEq] at eq
  exact eq

end Flags
end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Flags.pending
