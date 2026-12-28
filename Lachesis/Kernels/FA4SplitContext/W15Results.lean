import Kernels.FA4SplitContext.W15Counter

/-! # Every visible scheduling operation is on the predicted path

The ticket range is derived from the graph. Neither a value read back
from the mailbox nor a counter reply appears among the premises. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec Prepare Classical

variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j x b n m k s o : Nat} {z : State}
  {e q w : H.E} {v vq : Val}
  (F : Frame H) (D : Domains H) (G : Setup H)
include F D G

set_option maxHeartbeats 900000 in
theorem ranks :
    (updates H).card ≤ c.tickets c.batch ∧
    Set.InjOn (fun e => (H.X.ctaOf e).2) (↑(updates H)) ∧
    ∀ e ∈ updates H, H.X.rv e = .num (H.X.rank (updates H) e) ∧
      H.X.rank (updates H) e < c.tickets c.batch := by
  by_cases used : (updates H).Nonempty
  · obtain ⟨e,he⟩ := used
    obtain ⟨t,_,_,ht,_,ev⟩ := mem_updates.mp he
    have dest : Buffer.counter = .counter ∧ (0:Nat) = 0 := ⟨rfl,rfl⟩
    obtain ⟨z,u,d,hu,_,prep⟩ := wrote F (ended ht ev (by simp [update])) (.inl dest)
    have bs := H.bytes .counter (off:=0) (n:=4) (le_refl 4)
    refine H.counter (ls:=arrayBytes c p.ℓ .counter 0 4) (by simp [arrayBytes])
      (fun _ => bytesAt.heap bs) prep hu ?_ ?_ ?_
    · rintro w l wr hl hit
      obtain ⟨l,here,rfl⟩ := List.mem_map.mp hl
      by_cases ni : H.X.IsInit w
      · exact .inl ni
      right
      by_cases first : (H.X.ctaOf w).1 = 0
      · left
        refine unique F (x:=.counter) (b:=0) le_rfl here (byte_zero H _ 0) wr ni hit
          first (by rw [Writes,acc?,prep]; rfl) (not_init_own prep) ?_ ?_
        · rw [In,cell_fp hu (.inl dest) prep]
          exact List.mem_map.mpr ⟨_,byte_zero H _ 0,rfl⟩
        rw [ctaOf_own prep,H.cta_location,hu]
      exact .inr (mem_updates.mpr (D.counter w l wr ni hit here first))
    · intro w hw
      obtain ⟨u,i,y,hu,uid,ev⟩ := mem_updates.mp hw
      exact ⟨_,_,_,_,ev,hu,active F D hu (by omega) ev⟩
    intro d hd prior j hj rv _ _ e he co
    exact no_second F D G hd prior hj rv he co
  have nil := Finset.not_nonempty_iff_eq_empty.mp used
  simp [nil]

theorem ticket (live : x < c.tickets c.batch) :
    ∃ j < c.tickets c.batch, Answer H x j := by
  obtain ⟨_,inj,bound⟩ := ranks F D G
  by_cases seen : ∃ e ∈ updates H, (H.X.ctaOf e).2 = x
  · obtain ⟨e,he,eq⟩ := seen
    refine ⟨_,(bound _ he).2,?_⟩
    intro t ht tx tid i _ v w _ hw
    have hw' : w ∈ updates H := mem_updates.mpr ⟨_,_,_,ht,tid,hw⟩
    have same : (H.X.ctaOf w).2 = x := by rw [ctaOf_own hw,H.cta_location,tx]
    have id : w = e := inj hw' he (same.trans eq.symm)
    subst w
    exact (show H.X.rv e = v by rw [Exec.rv,acc?,hw]; rfl).symm.trans (bound _ he).1
  refine ⟨0,by omega,?_⟩
  intro t ht tx tid i _ v w _ hw
  exact (seen ⟨w,mem_updates.mpr ⟨_,_,_,ht,tid,hw⟩,by rw [ctaOf_own hw,H.cta_location,tx]⟩).elim

theorem message (ht : t.1.val = 1) (live : t.2.1.val < c.tickets c.batch)
    (hs : s < 4)
    (he : H.X.ev e = .own t (t,i) k
      (.acc ⟨Tile.shared t.2.1.val (2384+4*s) 4,.read .weak .ret v⟩))
    (hq : H.X.ev q = .own t (t,n) 1 (.acc ⟨Tile.shared t.2.1.val 2368 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) vq⟩))
    (lt : n < i) : v = .num (value c s) := by
  obtain ⟨j,hj,answer⟩ := ticket F D G live
  exact delivered F D G ht live hj answer hs he hq lt

theorem working (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1)) :
    ∃ j < c.tickets c.batch, ∃ z,
      ∃ P : Combine.Path H t (Tile.working c p f t b j) z 295,
        (∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) → P.post = [] := by
  obtain ⟨j,hj,answer⟩ := ticket F D G (hi.trans_le (c.tickets_mono hb))
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := segment (Tile.issued_live H ht warp hb lo hi hj) run
  exact ⟨j,hj,z,P,finished F D G ht warp P hb lo hi hj answer⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.ranks
#print axioms Lachesis.FA4SplitContext.W15.message
#print axioms Lachesis.FA4SplitContext.W15.working
