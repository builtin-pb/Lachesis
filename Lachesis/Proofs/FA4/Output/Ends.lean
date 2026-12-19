import Proofs.FA4.Output.Statement
import Proofs.FA4.Output.History
import Proofs.Kit.Value.Observe
import Proofs.Kit.Real

/-!
# Coherence-last observations of the two output footprints

Global ownership gives a single noninitial writer. An entire LSE
store fixes its full word. For an O half in a tensor copy, the two
slices fix precisely the low sixteen bits, and the observed number
fits its two bytes (`Exec.Returns`'s bound).
-/

namespace Lachesis.FA4.Out

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {a k n y : Nat} {ls : List Loc} {l : Loc} {w : E}

/-- The safety argument for either kernel provides exclusive ownership
of every written heap byte. -/
structure Endpoints (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  admitted : G.Admitted
  width : ∀ k a, (G.space (.heap k a)).bits = 8
  unique : ∀ {x y k a}, ¬G.IsInit x → G.Writes x → G.In x (.heap k a) →
    ¬G.IsInit y → G.Writes y → G.In y (.heap k a) → x = y

theorem History.endpoints (H : History d f G) : Endpoints G := by
  refine ⟨H.matrix.admitted,fun k a => ?_,?_⟩
  · rw [H.matrix.events.space]; rfl
  intro w e k a hn hw hl h _ hi
  exact Global.Touch.no_race H.matrix H.staging H.book.input.contract
    (H.book.uses H.matrix.events hn hl) (H.book.uses H.matrix.events h hi) hl hi hw

namespace Endpoints

variable (H : Endpoints G)
include H

theorem terminal (hls : bytesAt ℓ a k = some ls) (hn : ¬G.IsInit w) (hw : G.Writes w)
    (hf : ∀ l ∈ ls, G.In w l) (x : E) (l : Loc) :
    (l ∈ ls ∧ G.Writes x ∧ G.In x l ∧ ∀ e, G.Writes e → G.In e l → ¬G.co x e) ↔
      x = w ∧ l ∈ ls := by
  have before (l) (hl : l ∈ ls) (e) (he : G.Writes e) (hi : G.In e l) :
      w = e ∨ G.co e w := by
    by_cases h : G.IsInit e
    · exact .inr (H.admitted.wf.co_init _ _ h hw ⟨l,hi,hf l hl⟩ (by rintro rfl; exact hn h))
    obtain ⟨i,j,rfl⟩ := bytesAt.heap hls hl
    exact .inl (H.unique hn hw (hf _ hl) h he hi)
  constructor
  · rintro ⟨hl,hx,hi,hco⟩
    exact ⟨((before _ hl x hx hi).resolve_right (hco _ hw (hf l hl))).symm,hl⟩
  · rintro ⟨rfl,hl⟩
    refine ⟨hl,hw,hf l hl,fun e he hi hco => H.admitted.wf.co_irrefl x ?_⟩
    rcases before _ hl e he hi with rfl|h
    · exact hco
    · exact H.admitted.wf.co_trans _ _ _ hco h ⟨l,hf _ hl,hf _ hl⟩

theorem whole (hls : bytesAt ℓ a k = some ls)
    (hn : ¬G.IsInit w) (hw : G.Writes w) (hf : G.fp w = ls) (hv : G.wv w = .num n) (hb : n < 2^(8*k)) :
    ∀ x, Ends G ls x ↔ x = n := by
  have len := (mapM_getElem? hls).1.trans List.length_range
  have nd := bytesAt.distinct hls
  have hu := H.terminal hls hn hw (fun l hl => by rwa [Exec.In,hf])
  have bits (l) (hl : l ∈ ls) : (G.space l).bits = 8 := by
    obtain ⟨_,_,rfl⟩ := bytesAt.heap hls hl
    exact H.width _ _
  exact Exec.returns_whole hu hf hv (by rw [len]; exact hb) bits nd


theorem half (hls : bytesAt ℓ a 2 = some ls) (hn : ¬G.IsInit w) (hw : G.Writes w)
    (hv : G.wv w = .num n) (hy : y < 2^16)
    (parts : ∀ (i : Nat) l, ls[i]? = some l → (∃ p : Nat, (G.fp w)[p]? = some l) ∧
      ∀ p : Nat, (G.fp w)[p]? = some l → (Val.num n).part 8 p = (Val.num y).part 8 i) :
    Ends G ls y ∧ ∀ x, Ends G ls x → x = y := by
  have len := (mapM_getElem? hls).1.trans List.length_range
  have ne : ls ≠ [] := by intro h; simp [h] at len
  have hu := H.terminal hls hn hw (fun l hl => by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
    obtain ⟨_,hp⟩ := (parts _ _ hi).1
    exact List.mem_of_getElem? hp)
  have bits (l) (hl : l ∈ ls) : (G.space l).bits = 8 := by
    obtain ⟨_,_,rfl⟩ := bytesAt.heap hls hl
    exact H.width _ _
  exact Exec.returns_slice hu hv (by rw [len]; exact hy) bits parts

#print axioms whole
#print axioms half

end Endpoints
end Lachesis.FA4.Out
