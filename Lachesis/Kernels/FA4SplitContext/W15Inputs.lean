import Kernels.FA4SplitContext.W15Domains
import Kernels.FA4SplitContext.PreparePublish
import Kernels.FA4SplitContext.CScanValue

/-! # The actual replies to a forward warp's two scan loads

Every visible count read has begun after all prepare lanes exited.
The source is unique for each byte. The cumulative query offsets still
come from their initial bytes. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Prepare

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {b i k : Nat} {e : H.E}
  (F : Frame H) (D : Domains H) (ht : t.1.val = 1)

theorem ended {y} (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k y)
    (later : y ≠ .asyncWait .start) : Ended H := by
  obtain ⟨s,hs,_⟩ := H.started (by omega : 0 < t.1.val) ev later
  intro u hu
  exact H.exited (w:=s) ⟨t,by simp [thOf,hs],.inl ⟨⟨_,_,_,hs⟩,H.prereq (by omega)⟩⟩

include F D ht

theorem query (hb : b ≤ c.batch) (pc : Nat) :
    H.Forced t (read pc (Tile.words c p.ℓ .cuQ b) (c.q b)) := by
  rintro i m r _ ⟨v,rfl⟩ vis
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  have raw : H.X.ev e = .own t (t,i) 0
      (.acc ⟨(arrayBytes c p.ℓ .cuQ (4*b) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
    rw [ht]; exact ev
  have size : 4*b+4 ≤ c.bytes .cuQ := by change 4*b+4 ≤ 4*(c.batch+1); omega
  have val := H.prefix_load (x:=.cuQ) (by simp) hb raw (by
    intro w l rf
    obtain ⟨wr,_,hw,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
    rw [In,H.array_fp size raw] at hl
    obtain ⟨l,here,rfl⟩ := List.mem_map.mp hl
    exact not_written F (.inl rfl) hb (D.query b hb) w l wr hw here)
  rw [val]; rfl

theorem count_value (hb : b < c.batch) {v}
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨Tile.words c p.ℓ .counts b,.read .weak .ret v⟩)) :
    v = .num (c.count b) ∧
      ∀ l, H.X.In e l → ∃ w, H.X.rf w l e ∧ ¬H.X.IsInit w ∧ H.X.ctaOf w = (0,0) := by
  obtain ⟨once,thread⟩ := publication_of F (ended ht ev (by simp)) hb .counts (.inr rfl) (D.counts b hb)
  have bs := Prepare.bytes H (x:=.counts) (.inr rfl) hb
  have raw : H.X.ev e = .own t (t,i) k
      (.acc ⟨(arrayBytes c p.ℓ .counts (4*b) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
    rw [ht]; exact ev
  have size : 4*b+4 ≤ c.bytes .counts := by change 4*b+4 ≤ 4*c.batch; omega
  have fp := H.array_fp size raw
  have read : H.X.Reads e := by simp [Reads,acc?,ev,Op.reads]
  have source (l) (hit : H.X.In e l) :
      ∃ w, H.X.rf w l e ∧ ¬H.X.IsInit w ∧ H.X.ctaOf w = (0,0) := by
    have at_ := hit
    rw [In,fp] at at_
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp at_
    obtain ⟨ls,eq,_,all⟩ := once
    cases eq.symm.trans bs
    obtain ⟨w,wr,ni,hw,owner,only⟩ := all g hg
    obtain ⟨u,q,j,y,ew⟩ := thread g hg w wr ni hw
    have prev : H.X.thOf w = some u := by simp [thOf,ew]
    have hu : u.1.val = 0 := by
      rw [ctaOf_own ew,H.cta_location] at owner
      exact congrArg Prod.fst owner
    exact ⟨w,H.handoff prev (by omega) ev (by simp) (.inl rfl)
      (by simp [Plain,tcgen05,issueOf,ev]) (by simp [proxy,ev]) read hit wr hw ni only,ni,owner⟩
  have val := once.read H.ok bs read fp (fun l hl => by
    obtain ⟨w,rf,ni,_⟩ := source l hl
    exact ⟨w,rf,ni⟩)
  exact ⟨by simpa [rv,acc?,ev,Op.rv?,payload] using val,source⟩

theorem count (hb : b < c.batch) (pc : Nat) :
    H.Forced t (read pc (Tile.words c p.ℓ .counts b) (c.count b)) := by
  rintro i m r _ ⟨v,rfl⟩ vis
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  have at_ : H.X.ev e = .own t (t,i) 0
      (.acc ⟨Tile.words c p.ℓ .counts b,.read .weak .ret v⟩) := ev
  rw [(count_value F D ht hb at_).1]
  rfl

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.count
