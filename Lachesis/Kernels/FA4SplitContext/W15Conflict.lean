import Kernels.FA4SplitContext.W15Pair
import Kernels.FA4SplitContext.W15Race
import Kernels.FA4SplitContext.W15Isolated

/-! # Race check for writes of the scheduler warp

A peer need only be in the same launch. The checks for mailbox
payload, mailbox barriers, collectives, and global data are disjoint.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w d : H.E} {x o : Nat}
  {l : Location}

def StateReaders (H : History c S p f a) :=
  ∀ x < c.grid, ∀ empty, ∀ l ∈ Tile.shared x (offset empty) 8,
    ∀ e, ¬H.X.IsInit e → H.X.In e l → ¬H.X.Writes e → H.X.IsMemOp e →
      ∀ b, H.X.In e b ↔ b ∈ Tile.shared x (offset empty) 8

theorem in_payload (lo : 2384 ≤ o) (hi : o+4 ≤ 2400)
    (hit : l ∈ Tile.shared x o 4) : l ∈ Tile.shared x 2384 16 := by
  obtain ⟨j,hj,rfl⟩ := shared_byte hit
  refine List.mem_map.mpr ⟨o+j-2384,List.mem_range.mpr (by omega),?_⟩
  simp only [show 2384+(o+j-2384)=o+j by omega]


set_option maxHeartbeats 800000 in
theorem no_conflict (F : Frame H) (D : Domains H) (G : Setup H)
    (R : Readers H) (Y : StateReaders H) (C : CounterReaders H)
    {site : Nat → Nat}
    (A : ∀ u : S.Thread, u.1.val=1 → RegisterLane H u (site (u.2.2.val/128)))
    {κ : Fin S.launches.length} (idx : κ.val=1) (B : H.Barriers κ)
    (ht : t.1.val=1) (warp : t.2.2.val/32=15) (pres : H.Present t)
    (who : H.X.thOf w = some t) (launch : (H.X.ctaOf d).1 = 1)
    (wr : H.X.Writes w) (mem : H.X.IsMemOp d) (nd : ¬H.X.IsInit d)
    (hit : H.X.In w l) (atD : H.X.In d l)
    (bad : H.X.RaceAt l) (aw : ¬H.X.AtomicWith w d) : False := by
  obtain ⟨i,k,y,ev,_,effect⟩ := observe F D G ht warp pres who
  have ni := not_init_own ev
  have hx := (Tile.limits H ht).1
  cases effect with
  | quiet fp _ => simp [In,fp_own ev,fp] at hit
  | arg | input | wait | receive => simp [Writes,acc?,ev,Op.writes] at wr
  | warp m fp =>
    have eq : l = (S.prog.env t).meet full m := by
      rw [In,fp_own ev,fp,History.meet] at hit
      rw [History.meet]
      exact List.mem_singleton.mp hit
    subst l
    rw [History.meet,ht] at hit atD
    exact aw ((counted H _ _ _ _).atomic (.inr wr) mem ni nd hit atD)


  | bar fp =>
    have eq : l = (S.prog.env t).bar 0 := by
      rw [In,fp_own ev,fp,History.bar] at hit
      rw [History.bar]
      exact List.mem_singleton.mp hit
    subst l
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
        ((S.prog.env t).bar 0) := by rw [History.bar]; infer_instance
    exact aw ((H.barWord t B (ht.trans idx.symm)).atomic hit atD ni nd)
  | adj =>
    have eq : l = (some 1,Loc.wg t.2.1.val (t.2.2.val/128)) := by
      rw [In,fp_own ev] at hit
      exact List.mem_singleton.mp hit
    subst l
    exact aw (group_atomic A wr mem ni nd hit atD)
  | inc => exact aw (counter_atomic D C ht ev mem nd launch hit atD)
  | arrive odd =>
    unfold publishAt at ev
    rw [In,shared_fp ev] at hit
    exact no_race G hx hit (Y _ hx odd l hit) bad
  | store lo hi =>
    rw [In,shared_fp ev] at hit
    exact no_mail_race F D G R hx (in_payload lo hi hit) bad

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.no_conflict
