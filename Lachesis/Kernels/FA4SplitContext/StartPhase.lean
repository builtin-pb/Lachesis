import Kernels.FA4SplitContext.StartSites
import Kernels.FA4SplitContext.FBarriers
import Kernels.FA4SplitContext.PrepareBarAnswer
import Kernels.FA4SplitContext.CombinePoint

/-! # Ordinals zero and one of CTA barrier zero -/
namespace Lachesis.FA4SplitContext.Tile.Start
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k l m n w pc : Nat} {r : Record} {x : Entry Location} {z : State}
  {P : SetupPath H t z}


theorem record (H : History c S p f a) (ht : t.1.val = 1)
    (s : State) (v : Told) (hs : s.pc = pc) (hm : s.meets = m) :
    (⟨syncEvs (S.prog.env t) s full 0 false v ++
      barEvs ((S.prog.env t).bar 0) (0,none) 0 (S.prog.env t).ctaSize 1 true
        (v.own 2) (v.own 3),[]⟩ : Record) = Dispatch.barrier (S:=S) t m pc v := by
  have wt : Lachesis.weight (S.prog.env t) = 1 := by
    unfold Lachesis.weight
    rw [(units H ht).1]
    split <;> rfl
  simp only [Dispatch.barrier,Dispatch.rendezvous,syncEvs,meetEv,hs,hm,wt]

theorem Site.long (s : Site t x)
    (shape : x.shape m r) (large : 4 ≤ r.own.length) :
    x = barrier (S.prog.env t) 161 ∨ x = barrier (S.prog.env t) 177 := by
  cases s with
  | cta place => rcases place with rfl|rfl <;> simp
  | sync =>
    obtain ⟨_,_,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ := shape <;>
      simp [StepOut.fail,syncEvs] at large
  | twin => obtain ⟨_,_,rfl⟩ := shape; contradiction
  | load => obtain ⟨_,rfl⟩ := shape; contradiction
  | first | fence | init | cut => cases shape; contradiction

theorem bar_site (P : SetupPath H t z) (le : i ≤ P.pre.length) (at_ : H.barAt t i) :
    Marks P i (barrier (S.prog.env t) 161) ∨ Marks P i (barrier (S.prog.env t) 177) := by
  obtain ⟨_,_,_,hr⟩ := at_
  obtain ⟨x,m,tag,mem,shape⟩ := Prepare.mark P hr (by simp [Dispatch.Bar.arrival,syncEvs]) le
  rcases (site mem).long shape (Nat.le_refl 4) with rfl|rfl
  · exact .inl tag
  exact .inr tag

theorem phase (ht : t.1.val=1) (le : i ≤ P.pre.length)
    (where_ : pc = 161 ∨ pc = 177) (mark : Marks P i (barrier (S.prog.env t) pc)) :
    H.barIndex t i = if pc = 161 then 0 else 1 := by
  rcases where_ with rfl|rfl
  · change H.barIndex t i = 0
    by_contra ne
    obtain ⟨b,lt,past,_⟩ := H.barIndex_before t (i:=i) (j:=0) (by omega)
    rcases bar_site P (lt.le.trans le) past with tag|tag
    · have no : 162 < 162 := (W15.positions tag mark (startup_order ..)).mp lt
      omega
    have no : 178 < 162 := (W15.positions tag mark (startup_order ..)).mp lt
    omega
  change H.barIndex t i = 1
  obtain ⟨j,lt,tag,_,_,hr,sh,reply⟩ :=
    W15.earlier mark (startup_order ..) (List.mem_append_left _ (setupBars ..).1)
      (by change 162 < 178; decide)
  have gt := H.barIndex_lt t (setupBar H ht hr sh reply) lt
  by_contra ne
  obtain ⟨b,bi,past,ord⟩ := H.barIndex_before t (i:=i) (j:=1) (by omega)
  obtain ⟨d,db,earlier,_⟩ := H.barIndex_before t (i:=b) (j:=0) (by omega)
  rcases bar_site P (bi.le.trans le) past with cur|cur
  · rcases bar_site P ((db.trans bi).le.trans le) earlier with first|first
    · have no : 162 < 162 := (W15.positions first cur (startup_order ..)).mp db
      omega
    have no : 178 < 162 := (W15.positions first cur (startup_order ..)).mp db
    omega
  have no : 178 < 178 := (W15.positions cur mark (startup_order ..)).mp bi
  omega

end Lachesis.FA4SplitContext.Tile.Start
#print axioms Lachesis.FA4SplitContext.Tile.Start.phase
