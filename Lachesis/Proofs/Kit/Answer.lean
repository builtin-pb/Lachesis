import Proofs.Kit.Round

/-! # What a wait finds once all it waits for is done

At a stall, in the execution of the done events: a barrier's wait for a phase whose arrivals are all there answers (`past_phase`), and a read whose bytes have one last write, of a number, returns that number (`last_num`). -/

namespace Lachesis.Exec

theorem past_phase {I : Ids} [Fintype I.Th] {E : Type} {D : E → Prop}
    {X : Exec I E} {G : Exec I {e // D e}} {l : I.Loc} [lone : I.Lone l]
    {c : I.Cta} {n : Nat} {ι : {e // D e} → Nat} {p : Nat} {b : E} {t : I.Th}
    (ok : G.Admitted) (B : G.BarWord l c 0 n (fun _ => 1) ι)
    (init : ∃ z, G.IsInit z ∧ G.In z l)
    (hb : X.WaitsOn l p t b) (ht : G.cta t = c)
    (all : ∀ u, G.cta u = c → ∃ a, G.Arrives l 0 n 1 u a ∧ ι a = p) :
    X.AnswersLast G b := by
  classical
  obtain ⟨z,hi,hl⟩ := init
  obtain ⟨A,hA⟩ := B.finset
  obtain ⟨w,hw,hl,last⟩ := last_write (A := A) ok
    (fun x hx hn => (B.writes hx hn).imp_right fun ⟨u,h⟩ => (hA x).mpr ⟨u,h⟩)
    (fun x hx => by
      obtain ⟨_,arr⟩ := (hA x).mp hx
      exact ⟨(BarWord.arr_ev arr).2.1,(BarWord.arr_ev arr).2.2.1⟩) hi hl
  obtain ⟨s,hs,_⟩ := B.wv_bar ok hw hl
  have lt := B.last ok all ht hw hl last
  rw [hs] at lt
  refine ⟨.bar s,rfl,⟨w,l,(BarWord.wait_ev hb).2.1,hw,hl,last⟩,?_,?_⟩
  · intro y l' hy wy ly last'
    obtain ⟨_,_,_,he⟩ := hb
    obtain rfl : l' = l := by simpa [In,fp_own he,Ev.fp,lone.byte] using hy
    by_cases h : y = w
    · exact h ▸ hs
    rcases ok.wf.co_total _ _ wy hw ⟨_,ly,hl⟩ h with h|h
    · exact (last' _ hw hl h).elim
    · exact (last _ wy ly h).elim
  · obtain ⟨_,_,_,he⟩ := hb
    simp [acc?,he,Op.withVal,Op.answers,Cond.eval,Val.phase] at lt ⊢
    omega

theorem last_num {I : Ids} {E : Type} {G : Exec I E} {w : E}
    {word : List I.Loc} {n : Nat} {v : Val} {src : E → I.Loc → Prop}
    (fp : G.fp w = word) (val : G.wv w = .num n)
    (bits8 : ∀ l ∈ word, (G.space l).bits = 8) (size : n < 2^(8*word.length))
    (all : ∀ l ∈ word, src w l) (only : ∀ z l, src z l → z = w)
    (ret : G.Returns src word v) : v = .num n := by
  rcases ret with ⟨obj,z,l,hz,rfl⟩ | ⟨⟨a,rfl,bound⟩,parts⟩
  · obtain rfl := only z l hz
    rw [val] at obj
    cases obj
  rw [width_sum bits8] at bound
  refine congrArg Val.num (num_eq_of_parts bound size ?_)
  intro i hi
  have hit : word[i]? = some word[i] := List.getElem?_eq_getElem hi
  have bits' := bits8 _ (List.getElem_mem hi)
  have eq := (parts w word[i] (all _ (List.getElem_mem hi))).2 i i (bits n (8*i) 8)
    hit (by rw [fp]; exact hit) (by rw [val,bits',Val.part])
  rw [bits',Val.part,Option.some.injEq] at eq
  exact eq

end Lachesis.Exec
