import Kernels.FA4Backward.Main.LoadReadStats
import Kernels.FA4Backward.Contribution

/-! # The grid wait orders copies after preprocessing

The operations considered here are the read units of copy
instructions. A unit may be placed in another CTA through a shared
operand. All bytes of these source reads are global, so the issuing
CTA determines the unit's launch and the grid wait covers it. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
    {k a : Nat} {x : Buffer} {o r w : H.E} {v : Val} {l : Loc}
    {ls : List Place} {q : S.Thread × Nat}

theorem local_global (D : Setup S) (t : S.Thread) (H : History S) (a n : Nat) :
    ∀ b ∈ D.localBytes t a n, H.X.space b = .global := by
  intro z hz
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
  cases hb : bytesAt D.A.ℓ a n with
  | none => simp [hb] at hc
  | some ys =>
    rw [hb,Option.getD_some] at hc
    obtain ⟨d,e,rfl⟩ := bytesAt.heap hb hc
    exact H.heap t d e

theorem tensor_global {a : Tile} (h : Active D t) (v : a.Valid D.c) (H : History S) :
    ∀ b ∈ Tile.sources D a, H.X.space b = .global := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hi,live⟩ := List.mem_filter.mp hi
  obtain ⟨d,A,_,_,_,eq⟩ := allocLoc_byte (v.location (D:=D) hi live)
  rw [Tile.host,eq,← h.launch]
  exact H.heap t d _

theorem visible (h : Active D t)
    (own : H.X.ev o = .own t q k (.issue .bulkMb))
    (read : H.X.ev r = .unit o ⟨ls,.read .weak (.feed .src) v⟩)
    (heap : ∀ b ∈ ls, H.X.space b = .global)
    {s : S.Thread} (who : H.X.thOf w = some s) (pre : s.1.val = 0) :
    H.X.Cause w r := by
  have before : s.1.val < t.1.val := by rw [h.launch,pre]; decide
  refine H.visible D.inv D.ls before who (fun hn => H.unit_start hn own read) ?_ ?_ ?_
  · have ht : H.X.thOf r = some t := by simp only [thOf,read,own]
    have hf : ls.find? (H.X.space · = .shared) = none := List.find?_eq_none.2 fun b hb => by
      rw [heap b hb]; simp
    obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
    simp only [ctaOf,read,ht,hf,Option.map_none,Option.getD_none,ct] <;> rfl
  · refine ⟨by rw [tcgen05,read],?_⟩
    intro f hf
    simp only [issueOf,read,Option.some.injEq] at hf
    subst f
    exact ⟨by rw [tcgen05,own]; rfl,by rw [obj,acc?,read]; rfl⟩
  have all : ls.all (H.X.space · != .tmem) = true :=
    List.all_eq_true.mpr fun b hb => by simp [heap b hb]
  simp [proxy,read,Op.operand?,Op.obj,all,asyncOp,own,
    show AsyncOp.bulkMb.asyncProxy = true from rfl]

theorem statistic_no_init (h : Active D t) (sound : H.Sound)
    (own : H.X.ev o = .own t q k (.issue .bulkMb))
    (read : H.X.ev r = .unit o ⟨ls,.read .weak (.feed .src) v⟩)
    (heap : ∀ b ∈ ls, H.X.space b = .global)
    (hx : x = .dot ∨ x = .log₂) (ok : D.Access x a 1)
    (loc : D.A.ℓ.allocLoc 1 a = some l)
    (rf : H.X.rf w (none,l) r) : ¬H.X.IsInit w := by
  have need : S.launches[t.1].prereqs ≠ [] := by
    rw [History.prerequisites D.inv D.ls,h.launch]
    decide
  obtain ⟨_,start,_⟩ := H.unit_start need own read
  obtain ⟨e,s,_,hs,who,⟨_,_,_,_,ev⟩,writes,hit,_⟩ :=
    statistic_written h sound start hx ok loc
  have cause := visible h own read heap who hs.launch
  intro init
  exact H.ok.no_read_init rf init writes hit (by simp [IsInit,ev])
    (by rintro rfl; exact nomatch ev.symm.trans read) cause

theorem input_not_leftover (hx : x.input = true) (ok : D.Access x a 1)
    (loc : D.A.ℓ.allocLoc 1 a = some l)
    (rf : H.X.rf w (none,l) r) (init : H.X.IsInit w) : H.X.wv w ≠ .leftover := by
  obtain ⟨l',v',he⟩ := init
  have mem := (H.ok.wf.rf_wf _ _ _ rf).2.2.1
  simp only [In,fp,he,List.mem_singleton] at mem
  subst l'
  rw [wv,he]
  exact fun h => input_written hx ok loc ((H.graph.initial_value he).symm.trans h)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.statistic_no_init
#print axioms Lachesis.Backward.Main.Load.input_not_leftover
