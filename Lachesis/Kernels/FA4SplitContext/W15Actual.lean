import Kernels.FA4SplitContext.W15Safe
import Kernels.FA4SplitContext.PrepareHealth

/-! # The issued scheduler jobs in a completed graph

Every active CTA has one increment and every increment belongs to
an active CTA. The returned rank selects the sentinel request on the
next visit, independently of its order among the CTAs.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Exec Classical

variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x b i h s : Nat}

theorem lane_zero (H : History c S p f a) (hx : x < c.grid) :
    ∃ t : S.Thread, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val=480 := by
  let κ : Fin S.launches.length := ⟨1,by simp [H.launches]⟩
  have eq : S.launches[κ] = f :=
    Option.some.inj (calc
      some S.launches[κ] = S.launches[1]? := (List.getElem?_eq_getElem κ.isLt).symm
      _ = some f := by rw [H.launches]; rfl)
  have cx : x < S.launches[κ].ℓ.nctas := by
    rw [eq,KLaunch.nctas,H.contract.forward.1]
    simpa [PTX.vol] using hx
  have ct : 480 < S.launches[κ].ℓ.nthreads := by
    rw [eq,KLaunch.nthreads,H.contract.forward.2.1]
    decide
  exact ⟨⟨κ,⟨x,cx⟩,⟨480,ct⟩⟩,rfl,rfl,rfl⟩

variable (all : ∀ t, H.Present t) (D : Domains H) (G : Setup H) (done : S.prog.Complete H.runs)
include all D G done


theorem full_path (ht : t.1.val=1) (warp : t.2.2.val/32=15)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1))
    {j : Nat} (hj : j < c.tickets c.batch) (ans : Answer H t.2.1.val j) :
    let xs := Tile.working c p f t b j
    Track.Seen H t xs xs.length := by
  have F := Frame.whole all
  obtain ⟨z,run,ex⟩ := done.run (done.not_cancels H.no_cancel) t
  obtain ⟨P⟩ := segment (Tile.issued_live H ht warp hb lo hi hj) run.issues
  have good : Exact P := finished F D G ht warp P hb lo hi hj ans
  exact Track.complete_seen good (exit F D G ht warp (all t) run ex)

theorem issued_at (live : x < c.tickets c.batch) :
    ∃ e ∈ updates H, (H.X.ctaOf e).2 = x := by
  obtain ⟨t,ht,rfl,tid⟩ := lane_zero H (live.trans_le H.contract.tickets_le_grid)
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
  obtain ⟨j,hj,ans⟩ := ticket (Frame.whole all) D G live
  have seen := full_path all D G done ht (by omega) hb lo hi hj ans
  have guard : (S.prog.env t).lane.val = 0 := by rw [Tile.lane,tid]

  have mem : Tile.increment (Tile.words c p.ℓ .counter 0) j ∈ Tile.working c p f t b j := by
    simp [Tile.working,Tile.visits,Tile.responses,guard]
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨i,r,⟨v,rfl⟩,_,vis⟩ := seen (List.getElem?_eq_some_iff.mp hn).1 hn
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) (x:=update c p v) rfl
  exact ⟨e,mem_updates.mpr ⟨_,_,_,ht,tid,ev⟩,by rw [ctaOf_own ev,H.cta_location]⟩

theorem updates_size : (updates H).card = c.tickets c.batch := by
  have le := (ranks (Frame.whole all) D G).1
  have sub : Finset.range (c.tickets c.batch) ⊆
      (updates H).image (fun e => (H.X.ctaOf e).2) := by
    intro x hx
    exact Finset.mem_image.mpr (issued_at all D G done (Finset.mem_range.mp hx))
  have other := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range] at other
  exact le_antisymm le other


theorem owner_update (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16)
    (hs : s < c.count b) :
    ∃! e, e ∈ updates H ∧ (H.X.ctaOf e).2 = c.owner b i h s ∧
      ∃ j, H.X.rv e = .num j ∧ j < c.tickets c.batch ∧
        c.tickets c.batch ≤ j+c.grid ∧ j+c.grid+1 ≤ 296 := by
  have live := (H.contract.decode_owner hb hi hh hs).2.1.trans_le (c.tickets_mono hb)
  obtain ⟨e,mem,loc⟩ := issued_at all D G done live
  obtain ⟨_,inj,values⟩ := ranks (Frame.whole all) D G
  obtain ⟨val,lt⟩ := values _ mem
  obtain ⟨ends,le,_⟩ := H.contract.no_next_ticket lt
  exact ⟨e,⟨mem,loc,_,val,lt,ends,le⟩,fun _ hw => inj hw.1 mem (hw.2.1.trans loc.symm)⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.updates_size
#print axioms Lachesis.FA4SplitContext.W15.owner_update
