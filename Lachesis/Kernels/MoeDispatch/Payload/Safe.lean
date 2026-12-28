import Kernels.MoeDispatch.Combine.Coverage
import Kernels.MoeDispatch.Private.Safe
import Kernels.MoeDispatch.Payload.Rows
import Kernels.MoeDispatch.Maps.Safe
import Kernels.MoeDispatch.Protocol.Safety
import Kernels.MoeDispatch.Combine.OnlyWriter
import Kernels.MoeDispatch.Boundary.Output
import Kernels.MoeDispatch.Sanitize.Order

/-! # Global race freedom, including the gaps between calls

Control and data use separate ordering arguments. An input byte is
owned by at most one sender in a call. A return byte is owned locally
and may have one remote reader. In both directions the flag handovers
also order other calls that use the same byte for a different row. -/

namespace Lachesis.Dispatch.History.Sends.Protocol
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} {j q b : Nat} (P : D.Protocol F)
include P

theorem input_safe (hq : q < 8) (lo : At.payload C.capacity ≤ b)
    (hi : b < At.array C.capacity C.capacity 4) : ¬H.X.RaceAt (byte q b) := by
  have tag := Area.at_payload hq lo hi
  rintro ⟨w,e,ww,mem,nw,ne,wl,el,diff,weak,ab,ba,_⟩
  rcases mem with rd|wr
  · obtain ⟨_,⟨A⟩⟩ := P.replay
    cases D.load_by_area P.ready A tag rd ne el with
    | @payload t _ _ hk rank _ _ _ act =>
      have idx : t.1.val=Dispatch.launch (t.1.val/48) 3 q := by unfold Dispatch.launch; omega
      have h {i k fp v} (ev : H.X.ev e = .own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩)) : False := by
        have order := P.rows.input_read P.fences hq lo hi ww nw wl idx ev
        rcases le_or_gt (H.X.launchAt w/48) (t.1.val/48) with le|gt
        · exact ab (order.1 le).2
        exact ba (order.2 gt)
      cases act with
      | send => rename_i ev; simp [Reads,acc?,ev,Op.reads] at rd
      | _ => rename_i ev; exact h ev
  exact (P.rows.input_order P.fences hq lo hi ww nw wl wr ne el (ne_of_conflict ww nw diff weak)
    (P.single tag ww nw wl wr ne el)).elim ab ba

theorem staging_safe (hj : j < C.count) (hq : q < 8) (b : Nat) :
    ¬H.X.RaceAt (byte (localMem j q 5) b) := by
  rintro ⟨w,e,ww,mem,nw,ne,wl,el,diff,weak,ab,_⟩
  have priv := D.exclusive P.ready
  rcases mem with rd|wr
  · obtain ⟨_,⟨A⟩⟩ := P.replay
    cases D.load_by_area P.ready A (Area.private_at j q b (by decide : 5 < 7)) rd ne el with
    | input _ _ hp _ => omega
    | @staging t i k hk rank _ _ act =>
      have hr : t.1.val%8 < 8 := by omega
      have eq := Area.private_eq hq hr (by decide : 5 < 7) (by decide : 5 < 7) rank
      have idx : t.1.val=Dispatch.launch j 4 q := by unfold Dispatch.launch; omega
      cases act with
      | source => rename_i past ev; exact ab (priv.read hj hq ww nw wl idx ev past)
      | phase | count =>
        rename_i ev
        have h := (H.at_buffer ev hr el).1
        unfold localMem at h
        omega
      | _ => rename_i ev; simp [Reads,acc?,ev,Op.reads] at rd
  exact ne_of_conflict ww nw diff weak (priv.once hj hq ww nw wl wr ne el)

omit P in
private theorem zones {c : Nat} (hq : q < 8) :
    Area.atByte c q b ∈ [.clock,.done,.sent,.count,.dispatch,.combine] ∨
    Area.atByte c q b=.maps ∨ (At.payload c ≤ b ∧ b < At.array c c 4) ∨
    At.contributions c ≤ b := by
  unfold Area.atByte
  rw [ite_eq_right hq.not_ge]
  split_ifs with clock done sent count flag maps high combined <;> try exact .inl (by decide)
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨le_of_not_gt maps,high⟩))
  · exact .inr (.inr (.inr (le_of_not_gt combined)))

theorem workspace (hq : q < 8) (hb : b < At.size C.capacity) :
    ¬H.X.RaceAt (byte q b) := by
  obtain ⟨_,⟨A⟩⟩ := P.replay
  rcases zones (c:=C.capacity) (b:=b) hq with tag|maps|⟨lo,hi⟩|back
  · exact P.safe tag
  · exact D.map_safe P.ready A maps
  · exact P.input_safe hq lo hi
  exact Combine.return_safe (D.pull_only P.ready A) (Combine.Plans.covers (A.plans P.ready))
    P.rows P.fences (P.ready.plans (by decide) (by decide)) P.afterBar hq back hb

theorem race_free : ¬H.X.Race := by
  rintro ⟨l,race⟩
  obtain ⟨_,⟨A⟩⟩ := P.replay
  by_cases hg : H.X.space l=.global
  · obtain ⟨w,_,wr,_,ni,_,hit,_⟩ := id race
    rcases H.output_bounds P.ready D w l wr ni hit hg with
      ⟨m,hm,b,hb,rfl⟩|⟨j,hj,r,hr,p,hp,b,_,rfl⟩
    · exact P.workspace hm hb race
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact P.staging_safe hj hr b race
    exact A.output_safe P.ready (D.output_only P.ready A) hj hr b race
  exact (H.private_safe P.ready D A l hg).1 race

end Lachesis.Dispatch.History.Sends.Protocol
#print axioms Lachesis.Dispatch.History.Sends.Protocol.race_free
