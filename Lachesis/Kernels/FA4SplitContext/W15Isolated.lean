import Kernels.FA4SplitContext.W15Validity

/-! # Conflicts on the mailbox synchronization words

An initialization precedes every use. Arrivals are morally strong with
each other and with the CTA queries. The overlap test is a separate
obligation for the full scripts because an arbitrary suffix may include
a tensor read whose footprint was computed from a bad reply.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location)

variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x : Nat} {empty : Bool} {e w z : H.E} {l : Location}

theorem Fresh.across (G : Setup H) (hx : x < c.grid) (init : Fresh H x empty z)
    (use : Arrived H x empty e ∨ Sampled H x empty e) : H.X.Cause z e := by
  obtain ⟨u,hu,ca⟩ := G.ready x hx empty e use
  rwa [G.unique x hx empty z u init hu]

theorem Fresh.self (h : Fresh H x empty z) : H.X.AtomicWith z z := by
  obtain ⟨_,_,_,_,ev⟩ := h
  exact .inl ⟨.inl ⟨_,_,_,_,_,_,_,ev,ev⟩,rfl,fun _ _ => ⟨fun _ => Iff.rfl,.inl rfl⟩⟩

theorem no_race (G : Setup H) (hx : x < c.grid) (hl : l ∈ Tile.shared x (offset empty) 8)
    (reads : ∀ e, ¬H.X.IsInit e → H.X.In e l → ¬H.X.Writes e → H.X.IsMemOp e →
      ∀ b, H.X.In e b ↔ b ∈ Tile.shared x (offset empty) 8) :
    ¬H.X.RaceAt l := by
  rintro ⟨a,b,wr,mem,na,nb,ha,hb,_,atomic,ab,ba,_⟩

  have anyB : H.X.Writes b ∨ ∀ y, H.X.In b y ↔ y ∈ Tile.shared x (offset empty) 8 := by
    by_cases wb : H.X.Writes b
    · exact .inl wb
    exact .inr (reads _ nb hb wb mem)
  have hb' := G.traffic x hx empty l hl b anyB nb hb
  rcases G.traffic x hx empty l hl a (.inl wr) na ha with fresh|arr|read
  · rcases hb' with init|active
    · obtain rfl := G.unique x hx empty a b fresh init
      exact atomic fresh.self
    exact ab (fresh.across G hx active)
  · rcases hb' with init|active
    · exact ba (init.across G hx (.inl arr))
    exact atomic (arr.strong active).atomic
  obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := read
  simp [Writes,acc?,ev,Op.writes] at wr

theorem no_reinit (G : Setup H) (hx : x < c.grid) (hl : l ∈ Tile.shared x (offset empty) 8)
    (wr : H.X.Writes w) (na : ¬H.X.IsInit w) (hw : H.X.In w l)
    (wr' : H.X.Writes e) (nb : ¬H.X.IsInit e) (he : H.X.In e l) (co : H.X.co w e) :
    H.X.Reads e := by
  rcases G.traffic x hx empty l hl e (.inl wr') nb he with init|arr|sample
  · rcases G.traffic x hx empty l hl w (.inl wr) na hw with init'|use
    · obtain rfl := G.unique x hx empty w e init' init
      exact (H.ok.wf.co_irrefl _ co).elim
    exact (H.ok.cohCause _ _ (.inr (.inl co)) (init.across G hx use)).elim

  · obtain ⟨_,_,_,_,_,_,ev⟩ := arr
    rw [Reads,acc?,ev]; rfl
  obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := sample
  rw [Reads,acc?,ev]; rfl

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.no_race
#print axioms Lachesis.FA4SplitContext.W15.no_reinit
