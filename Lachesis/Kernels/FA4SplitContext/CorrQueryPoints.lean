import Kernels.FA4SplitContext.CorrQuerySplit

/-! # Exact action numbers of the two transfers -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Prepare Tile Loader Strip
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {winner : Fin 32} {k fk : KLaunch}
  {pc x row h n m top i j b u q d : Nat} {r : Record}
  {es xs : List (Entry Location)} {y : Entry Location}

def Opening (x u : Nat) (y : Entry Location) :=
  ∃ pc, y = release pc (shared x (8*u) 8) 49152

def Slice (c : FA4SplitContext.Call) (k : KLaunch) (x u d : Nat) (y : Entry Location) :=
  ∃ pc row h, y = direct pc c k x .q c.queries (64*d) row h (query u d) (8*u)

def Due (c : FA4SplitContext.Call) (k : KLaunch) (x u j q : Nat) (y : Entry Location) :=
  q=j+3 ∧ Opening x u y ∨ ∃ d<3, q=j+5+2*d ∧ Slice c k x u d y

set_option maxHeartbeats 950000 in
private theorem stages (hit : (stage e winner c k x u row h)[q]? = some y)
    (shape : y.shape m r) (need : Wanted r) :
    winner=e.lane ∧ Due c k x u (0:Nat) q y := by
  by_cases win : winner=e.lane
  · have lt := (List.getElem?_eq_some_iff.mp hit).1
    have hi : q<10 := by simpa [stage,beginQ,queries,byWinner,win] using lt
    refine ⟨win,?_⟩
    unfold stage beginQ queries at hit
    simp only [byWinner,win,↓reduceIte,List.cons_append,List.nil_append] at hit
    interval_cases q <;> cases hit
    · exact (Plain.wait shape need).elim
    · exact (Plain.wait shape need).elim
    · exact (Plain.meeting shape need).elim
    · exact .inl ⟨rfl,_,rfl⟩
    · exact (Plain.meeting shape need).elim
    · exact .inr ⟨0,by decide,rfl,_,_,_,rfl⟩
    · exact (Plain.meeting shape need).elim
    · exact .inr ⟨1,by decide,rfl,_,_,_,rfl⟩
    · exact (Plain.meeting shape need).elim
    · exact .inr ⟨2,by decide,rfl,_,_,_,rfl⟩
  have clear : Clears (stage e winner c k x u row h) := by
    simp [stage,beginQ,queries,byWinner,win]
  exact (clear _ (List.mem_of_getElem? hit) shape need).elim

private theorem rearmed (hit : (extra e winner x)[q]? = some y)
    (shape : y.shape m r) (need : Wanted r) :
    winner=e.lane ∧ q=2 ∧ Opening x 1 y := by
  by_cases win : winner=e.lane
  · have lt := (List.getElem?_eq_some_iff.mp hit).1
    have hi : q<4 := by simpa [extra,rearm,win] using lt
    simp only [extra,rearm,win,↓reduceIte] at hit
    interval_cases q <;> cases hit
    · exact (Plain.wait shape need).elim
    · exact (Plain.meeting shape need).elim
    · exact ⟨win,rfl,_,rfl⟩
    exact (Plain.endStep shape need).elim
  have clear : Clears (extra e winner x) := by simp [extra,rearm,win]
  exact (clear _ (List.mem_of_getElem? hit) shape need).elim

private theorem part (hit : (es++xs)[q]? = some y) :
    es[q]? = some y ∨ ∃ k, xs[k]? = some y ∧ q=es.length+k := by
  by_cases le : q<es.length
  · exact .inl (by rwa [List.getElem?_append_left le] at hit)
  rw [List.getElem?_append_right (by omega)] at hit
  exact .inr ⟨_,hit,by omega⟩

def Positions (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread)
    (b start last : Nat) :=
  ∀ ⦃q y m r⦄, (Loader.active c p f t b)[q]?=some y → y.shape m r → Wanted r →
    Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full) = (S.prog.env t).lane ∧
    (Elsewhere c p.ℓ f.ℓ t.2.1.val b y ∨
     (∃ u<2, Due c p.ℓ t.2.1.val u (start+10*u) q y) ∨
     (q=last+2 ∧ Opening t.2.1.val 1 y ∧
       (Loader.active c p f t b)[last]? = some (observe 1353 (shared t.2.1.val 8 8) false)))

theorem positions (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b : Nat) :
    ∃ start last, Positions c p f t b start last := by
  obtain ⟨row,h,L,M,a,g,eq⟩ := divide c p f t b
  refine ⟨L.length,L.length+20+M.length,?_⟩
  intro q y m r hit shape need
  rw [eq] at hit
  rcases part hit with left|⟨p0,hit,h0⟩
  · exact (a _ (List.mem_of_getElem? left)).elim
      (fun no => (no shape need).elim) (fun yes => ⟨yes.1,.inl yes.2⟩)
  rcases part hit with lower|⟨p1,hit,h1⟩
  · obtain ⟨win,here⟩ := stages lower shape need
    refine ⟨win,.inr (.inl ⟨0,by decide,?_⟩)⟩
    rcases here with ⟨at_,op⟩|⟨d,hd,at_,load⟩
    · exact .inl ⟨by omega,op⟩
    exact .inr ⟨d,hd,by omega,load⟩
  let e := S.prog.env t
  let w := Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)
  have len (u) (win : w=e.lane) :
      (stage e w c p.ℓ t.2.1.val u row h).length=10 := by
    simp [stage,beginQ,queries,byWinner,win]
  rcases part hit with upper|⟨p2,hit,h2⟩
  · obtain ⟨win,here⟩ := stages upper shape need
    rw [len 0 win] at h1
    refine ⟨win,.inr (.inl ⟨1,by decide,?_⟩)⟩
    rcases here with ⟨at_,op⟩|⟨d,hd,at_,load⟩
    · exact .inl ⟨by omega,op⟩
    exact .inr ⟨d,hd,by omega,load⟩
  rcases part hit with mid|⟨p3,hit,h3⟩
  · exact (g _ (List.mem_of_getElem? mid)).elim
      (fun no => (no shape need).elim) (fun yes => ⟨yes.1,.inl yes.2⟩)
  obtain ⟨win,q',op⟩ := rearmed hit shape need
  rw [len 0 win] at h1
  rw [len 1 win] at h2
  refine ⟨win,.inr (.inr ⟨by omega,op,?_⟩)⟩
  rw [eq]
  rw [List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by rw [len 0 win]; omega),len 0 win]
  rw [List.getElem?_append_right (by rw [len 1 win]; omega),len 1 win]
  rw [List.getElem?_append_right (by omega),show L.length+20+M.length-L.length-10-10-M.length=0 by omega]
  rfl

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.positions
