import Kernels.FA4SplitContext.CorrQueryCharges
import Kernels.FA4SplitContext.SoftEarlier
import Kernels.FA4SplitContext.CorrLowObject

/-! # Separating the completed phase from the loader's final rearm -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Exec Prepare Tile Loader Classical
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {e e' z : H.E} {k x u b q i j d s : Nat}
  {r : Record} {y : Ev Location} {w : Entry Location} {v : State}
  {P : Combine.Path H t (Loader.active c p f t b) v 89547}

theorem Marked.editor (mk : Marked H t k z y)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (hb : b<c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1)) :
    Editor S f t.2.1.val t := by
  obtain ⟨_,P,ok⟩ := live_path F D G R mk.ht mk.warp hb lo hi
  obtain ⟨_,_,sites⟩ := positions c p f t b
  obtain ⟨r,hr,mem⟩ := mk.need
  have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; simp [Wanted] at mem
  obtain ⟨q,w,pos,get,shape⟩ := Combine.at_point P (ok.seen mk.ev) hr ne
  have win := (sites get shape mem).1
  rw [mk.warp] at win
  exact ⟨mk.ht,rfl,mk.warp,win⟩

def Early (P : Combine.Path H t (Loader.active c p f t b) v 89547)
    (i u : Nat) (e : H.E) :=
  Charged P (i+10*u+3) true e ∨ ∃ d<3, Charged P (i+10*u+5+2*d) false e

def Later (P : Combine.Path H t (Loader.active c p f t b) v 89547)
    (j u : Nat) (e : H.E) :=
  Charged P (j+2) true e ∧ ∃ d n v,
    H.X.ev d = .own t (t,n) 1 (.acc ⟨shared t.2.1.val (8*u) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩) ∧ H.X.po d e

theorem entries (L : Lane H t b) (U : H.Units)
    (ok : Combine.Checked P (Loader.active c p f t b).length)
    (sites : Positions c p f t b i j) (hu : u<2)
    (arr : e ∈ traffic H t.2.1.val (8*u)) :
    Early P i u e ∨ Later P j u e := by
  obtain ⟨t',k,z,y,same,mk,pay⟩ := from_sender L.frame hu (traffic_iff.mp arr)
  have win := mk.editor L.frame L.inputs L.setup L.receipts L.host
    (by rw [same]; exact L.low) (by rw [same]; exact L.high)
  rw [same] at win
  obtain rfl := L.editor.unique win
  obtain ⟨q,w,pt,get,⟨s,_,⟨rfl,op⟩|⟨d,hd,rfl,load⟩⟩|⟨rfl,op,prior⟩⟩ :=
    exact_position L U ok sites mk (pay.evidence hu)
  · obtain ⟨rfl,_,charge⟩ := pay.credit mk pt get op
    exact .inl (.inl charge)
  · obtain ⟨rfl,charge⟩ := pay.signal mk pt get load
    exact .inl (.inr ⟨_,hd,charge⟩)
  obtain ⟨rfl,rfl,charge⟩ := pay.credit mk pt get op
  obtain ⟨lt,_,hr,⟨_,w,rfl⟩,_⟩ := pt.prior (k:=j) (by omega) prior
  obtain ⟨d,act⟩ := Soft.Link.earlier_stage (k:=1) (op:=.read (.strong .acquire .cta)
    (.wait (.parity false)) w) mk.ev (.inl lt) hr rfl
  exact .inr ⟨charge,d,_,_,act.event,H.po act.event mk.ev (.inl lt)⟩

def Slot (P : Combine.Path H t (Loader.active c p f t b) v 89547)
    (i u n : Nat) (e : H.E) :=
  if n=0 then Charged P (i+10*u+3) true e
  else Charged P (i+10*u+5+2*(n-1)) false e

theorem bounds {C : Finset H.E} (first : ∀ e ∈ C, Early P i u e) :
    C.card ≤ 4 ∧ C.sum (Query.count H) ≤ 1 := by
  have slots (e : H.E) : ∃ n : Nat, n<4 ∧ (e∈C → Slot P i u n e) := by
    by_cases he : e ∈ C
    · rcases first e he with one|⟨d,hd,raw⟩
      · exact ⟨0,by decide,fun _ => one⟩
      exact ⟨d+1,by omega,fun _ => by simpa [Slot] using raw⟩
    exact ⟨0,by decide,fun h => (he h).elim⟩
  choose g small holds using slots
  constructor
  · have maps : Set.MapsTo g (↑C) (↑(Finset.range 4)) :=
      fun e _ => Finset.mem_range.mpr (small e)
    have inj : Set.InjOn g (↑C) := by
      intro x hx y hy eq
      have h := holds x hx
      rw [eq] at h
      have h' := holds y hy
      unfold Slot at h h'
      split at h <;> split at h' <;> first | contradiction | exact h.unique h'
    simpa using Finset.card_le_card_of_injOn g maps inj
  have one : (C.filter (fun e => H.X.IsThread e)).card ≤ 1 := by
    have found (e) (he : e ∈ C.filter (fun e => H.X.IsThread e)) :
        Charged P (i+10*u+3) true e := by
      obtain ⟨mem,th⟩ := Finset.mem_filter.mp he
      rcases first e mem with h|⟨d,_,_,price,_⟩
      · exact h
      simp [Query.count,th] at price
    exact Finset.card_le_one.mpr fun x hx y hy => (found x hx).unique (found y hy)
  rw [Finset.card_filter] at one
  exact one

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.entries
