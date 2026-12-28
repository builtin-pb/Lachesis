import Kernels.FA4SplitContext.W15Setup
import Kernels.FA4SplitContext.W15Word
import Kernels.FA4SplitContext.PrepareBarIndex

/-! # The two mailbox mbarriers in the admitted graph

The history is all visible arrival operations on the given word.
A full or empty wait can already be interpreted when a suffix or an
entire warp has yet to be accounted for. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Classical
open Dispatch (Location)

variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j x k n o : Nat} {empty : Bool} {z e w : H.E}

noncomputable def arrivals (H : History c S p f a) (x : Nat) (empty : Bool) : Finset H.E :=
  (H.graph.finite_own (Q:=Arrived H x empty) (fun _ ⟨_,_,_,_,_,_,ev⟩ => ⟨_,_,_,_,ev⟩)).toFinset

theorem mem_arrivals : e ∈ arrivals H x empty ↔ Arrived H x empty e := by
  simp [arrivals]

theorem Fresh.fp (fresh : Fresh H x empty z) : H.X.fp z = Tile.shared x (offset empty) 8 := by
  obtain ⟨_,_,_,_,ev⟩ := fresh
  exact shared_fp ev

theorem Fresh.first_byte (fresh : Fresh H x empty z) :
    ∃ l ∈ Tile.shared x (offset empty) 8, H.X.In z l := by
  have hit : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (offset empty + 0)) ∈
      Tile.shared x (offset empty) 8 := List.mem_map.mpr ⟨0,by simp,rfl⟩
  exact ⟨_,hit,by rwa [In,fresh.fp]⟩

theorem on_cta {q y} (h : H.X.ev e = .own t q k y)
    (ht : t.1.val = 1) (tx : t.2.1.val = x) : H.X.ctaOf e = (1,x) := by
  simp [ctaOf,thOf,h,H.cta_location,ht,tx]

theorem Arrived.strong (ha : Arrived H x empty e)
    (hb : Arrived H x empty w ∨ Sampled H x empty w) : H.X.MorallyStrong e w := by
  obtain ⟨t,i,v,ht,tx,_,he⟩ := ha
  rcases hb with ⟨u,j,y,hu,ux,_,hw⟩|⟨u,j,k,s,q,y,hu,ux,hw⟩
  all_goals
    exact MorallyStrong.of_cta he hw
      ((on_cta he ht tx).trans (on_cta hw hu ux).symm) rfl rfl

theorem releases : ∀ e ∈ arrivals H x empty, H.X.rel e = true := by
  intro e he
  obtain ⟨_,_,_,_,_,_,ev⟩ := mem_arrivals.mp he
  rw [rel,acc?,ev]
  rfl

variable (G : Setup H) (hx : x < c.grid) (fresh : Fresh H x empty z)
include G hx fresh

private theorem traffic (fp : H.X.SameFp e z) (ni : ¬H.X.IsInit e) :
    Fresh H x empty e ∨ Arrived H x empty e ∨ Sampled H x empty e := by
  obtain ⟨l,hl,hit⟩ := fresh.first_byte
  exact G.traffic _ hx _ l hl _ (.inr (by intro b; rw [fp b, In, fresh.fp])) ni ((fp l).mpr hit)

private theorem reading (rd : H.X.Reads e) (fp : H.X.SameFp e z) (ni : ¬H.X.IsInit e) :
    Arrived H x empty e ∨ Sampled H x empty e := by
  rcases traffic G hx fresh fp ni with ⟨_,_,_,_,ev⟩|h
  · simp [Reads,acc?,ev,Op.reads] at rd
  exact h

private theorem default_address (fp : H.X.SameFp e z) (ni : ¬H.X.IsInit e) :
    H.X.address e = some 0 := by
  rcases traffic G hx fresh fp ni with ⟨_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,_,_,ev⟩
  all_goals rw [address,ev]; rfl

set_option maxHeartbeats 900000 in
theorem mailbox : H.X.MbWord (arrivals H x empty) z (capacity empty) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rintro w wr ⟨l,hw,hl⟩
    by_cases ni : H.X.IsInit w
    · exact .inl ni
    rw [In,fresh.fp] at hl
    rcases G.traffic _ hx empty _ hl _ (.inl wr) ni hw with init|arr|⟨_,_,_,_,_,_,_,_,ev⟩
    · exact .inr (.inl (G.unique _ hx empty _ _ init fresh))
    · exact .inr (.inr (mem_arrivals.mpr arr))
    simp [Writes,acc?,ev,Op.writes] at wr
  · obtain ⟨_,_,_,_,ev⟩ := fresh
    exact ⟨_,_,_,_,ev⟩
  · obtain ⟨_,_,hit⟩ := fresh.first_byte
    exact ⟨_,hit⟩
  · intro b rd fp ni
    obtain ⟨w,hw,cause⟩ := G.ready _ hx empty _ (reading G hx fresh rd fp ni)
    rwa [G.unique _ hx empty _ _ fresh hw]
  · intro a ha b rd fp ni
    exact (mem_arrivals.mp ha).strong (reading G hx fresh rd fp ni)
  · intro a b ha hb na nb
    rw [default_address G hx fresh ha na,default_address G hx fresh hb nb]
  intro a ha
  obtain ⟨_,_,_,_,_,_,ev⟩ := mem_arrivals.mp ha
  exact ⟨by rw [Reads,acc?,ev]; rfl,by rw [Writes,acc?,ev]; rfl,not_init_own ev,
    fun _ => by rw [In,In,shared_fp ev,fresh.fp],by rw [wv,rv,acc?,ev]; rfl⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.mailbox
