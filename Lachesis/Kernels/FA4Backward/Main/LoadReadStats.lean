import Kernels.FA4Backward.Main.LoadRead
import Kernels.FA4Backward.Pre.Row

/-! # Origin of every statistics byte in a main-load record

Use the one-byte result of `Load.bulk_read`. There are no padding
bytes between the words, packs, or batches. A completed preprocess
has written every such byte, independently of the values of its own
inputs. This fact needs no assumption about uninitialized reads. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {x : Buffer} {a : Nat}
    {H : History S} {l : Loc}

theorem input_written (hx : x.input = true) (ok : D.Access x a 1)
    (loc : D.A.ℓ.allocLoc 1 a = some l) :
    S.prog.init (none,l) ≠ .leftover := by
  have lo := ok.lo
  have up := ok.hi
  refine D.inv.input_written D.ls D.adm (x:=x) hx (o:=a-D.c.base x)
    (n:=1) (ls:=[l]) (by omega) ?_ (.head _)
  rw [Nat.add_sub_of_le lo]
  simp [bytesAt,List.range_one,List.mapM_cons,loc]

private theorem rectangle {k m n : Nat} (h : k < m*n) :
    ∃ i < m, ∃ j < n, k = i*n+j := by
  have hn : 0 < n := Nat.pos_of_mul_pos_left ((Nat.zero_le k).trans_lt h)
  exact ⟨k/n,(Nat.div_lt_iff_lt_mul hn).mpr h,k%n,Nat.mod_lt k hn,
    by rw [Nat.mul_comm, Nat.div_add_mod]⟩

theorem statistic_address (hx : x = .dot ∨ x = .log₂) (ok : D.Access x a 1) :
    ∃ b h i d, b < D.c.batch ∧ h < D.c.channels .q ∧ i < D.c.queries ∧ d < 4 ∧
      a = statistic D.c x b h i + d := by
  have bytes : D.c.bytes x = D.c.batch*(4*D.c.plane x) := by
    rcases hx with rfl|rfl <;> rfl
  have plane : D.c.plane x = D.c.packs*D.c.padded .q := by
    rcases hx with rfl|rfl <;> rfl
  have stride : D.c.stride x = D.c.padded .q := by
    rcases hx with rfl|rfl <;> rfl
  have lo := ok.lo
  have up := ok.hi
  rw [bytes] at up
  obtain ⟨b,hb,j,hj,eq⟩ := rectangle (by omega :
    a-D.c.base x < D.c.batch*(4*D.c.plane x))
  have hj' : j / 4 < D.c.packs*D.c.padded .q := by rw [← plane]; omega
  obtain ⟨g,hg,r,hr,pos⟩ := rectangle hj'
  refine ⟨b,4*g+r%4,r/4,j%4,hb,?_,?_,by omega,?_⟩
  · simp only [Call.packs,Call.channels] at hg ⊢; omega
  · simp only [Call.padded] at hr; omega
  rw [statistic,stride,show (4*g+r%4)/4 = g by omega,show (4*g+r%4)%4 = r%4 by omega]
  rw [show b*(4*D.c.plane x) = 4*(b*D.c.plane x) by ring] at eq
  omega

open Pre in
private theorem logged
    (done : ∀ t : S.Thread, Pre.Active D t → ∃ c, Computed D H t c)
    (hx : x = .dot ∨ x = .log₂) {b h i : Nat}
    (hb : b < D.c.batch) (hh : h < D.c.channels .q) (hi : i < D.c.queries) :
    ∃ w, Saved D H b h i x w := by
  rcases hx with rfl|rfl
  · obtain ⟨t,row,tid_eq⟩ := Pre.pick D hb hh hi (show 16*(packedRow h i%16) < 256 by omega)
    obtain ⟨c,hc⟩ := done t row.toActive
    exact ⟨_,row.dot tid_eq hc⟩
  obtain ⟨t,row,tid_eq⟩ := Pre.pick D hb hh hi (show packedRow h i < 256 by unfold packedRow; omega)
  obtain ⟨c,hc⟩ := done t row.toActive
  have lt : tid t < 128 := by unfold packedRow at tid_eq; omega
  have end_ := hc.1.2.2.2
  rw [LogStore,ite_eq_left lt] at end_
  obtain ⟨_,_,w,store,_⟩ := end_
  obtain ⟨n,hr⟩ := hc.record (r:=logRecord D t w) (by
    exact .tail _ (List.mem_append_left _ (by rw [store]; exact .head _)))
  rw [logRecord,stat,tid_eq,row.by_batch,row.by_head,row.by_token] at hr
  exact ⟨w,t,row,n,hr⟩

/-- Every classified byte of a linear copy has a numeric writing
event in preprocessing as soon as that launch is complete. -/
theorem statistic_written
    {s : S.Thread} {w : H.E} (hs : Active D s) (sound : H.Sound)
    (start : H.X.ev w = .own s (s,0) 0 (.asyncWait .start))
    (hx : x = .dot ∨ x = .log₂) (ok : D.Access x a 1)
    (loc : D.A.ℓ.allocLoc 1 a = some l) :
    ∃ e t w, Pre.Active D t ∧ H.X.thOf e = some t ∧ H.X.IsThread e ∧
      H.X.Writes e ∧ H.X.In e (none,l) ∧ H.X.wv e = .num w := by
  have ended (t : S.Thread) (ht : Pre.Active D t) :
      ∃ rr k e, H.X.ev e = .own t rr k .exit :=
    H.exited D (H.waits D.inv D.ls start ht.launch (by rw [hs.launch]; decide))
  have done (t : S.Thread) (ht : Pre.Active D t) : ∃ c, Pre.Computed D H t c := by
    obtain ⟨_,_,_,ev⟩ := ended t ht
    exact Pre.departed sound ht ev
  obtain ⟨b,h,i,d,hb,hh,hi,hd,rfl⟩ := statistic_address hx ok
  obtain ⟨w,t,row,n,hr⟩ := logged done hx hb hh hi
  have entry : ownAt H.runs t n 0 0 = some (.acc
      ⟨D.localBytes t (statistic D.c x b h i) 4,.write .weak (w%2^32)⟩) :=
    History.store (k:=0) (v:=w) hr (by decide) rfl
  obtain ⟨_,_,_,exit⟩ := ended t row.toActive
  obtain ⟨e,he⟩ := H.covered_exit D exit n entry
  refine ⟨e,t,w%2^32,row.toActive,?_,⟨_,_,_,_,he⟩,?_,?_,?_⟩
  · rw [thOf,he]
  · rw [Writes,acc?,he] <;> rfl
  · have bound := row.toActive.stat_access hx
      (show Pre.packedRow h i < 128 by unfold Pre.packedRow; omega)
    rw [Pre.stat,row.by_batch,row.by_head,row.by_token] at bound
    obtain ⟨ls,hb,hm,_⟩ := bound.bytes t (win:=.sp .global) (.inl rfl)
    rw [In,fp_own he]
    simp only [Ev.fp,hm,D.inv.mapped_bytes D.ls hb]
    refine List.mem_map.mpr ⟨l,List.mem_iff_getElem?.mpr ⟨d,?_⟩,rfl⟩
    rw [← (mapM_getElem? hb).2 d,List.getElem?_range hd,Option.bind_some]
    exact loc
  rw [wv,acc?,he] <;> rfl

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.statistic_written
