import Kernels.SparseAttention.SoftFamily
import Kernels.SparseAttention.SoftTraceFinal
import Kernels.SparseAttention.OutputSource
import Kernels.SparseAttention.OutputResult

/-! # The final publication of a softmax family

Only the elected lanes of the first two warps send output vectors.
The two warps of the first score block alone write the statistics.
All four warps contribute shared vectors to the eight bulk stores. -/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {c : Fin k.nctas} {r I b j h v : Nat}
    {F : Soft.Family k runs c r I}

def writeAt (a : Soft.Profile) (t : Thread k) (j v : Nat) :=
  a.output.pos (3+j*period t a.last.live+loads a.last.live+v)

def sendAt (a : Soft.Profile) (t : Thread k) (j : Nat) :=
  a.output.pos (3+j*period t a.last.live+loads a.last.live+11+extra j)

def Sole (X : Exec (ids (Thread k) Nat Nat Loc) E) (cp : E) :=
  ∀ l ∈ X.fp cp, ∀ x, X.Writes x → ¬X.IsInit x → X.In x l → x = cp

def Transfers (F : Soft.Family k runs c r I) (X : Exec (ids (Thread k) Nat Nat Loc) E)
    (P : E → E → Prop) : Prop :=
  ∀ h < 64, elected (F.thread 0 h) → ∀ j < 4, ∀ issue rd a f,
    let t := F.thread 0 h
    X.ev issue = .own t (t,sendAt (F.lane 0 h) t j) 0 (.issue .bulkGroup) →
    X.ev rd = .unit issue ⟨f,.read .weak (.feed .src) a⟩ →
      ∀ l < 64, ∀ v < 8, ∀ wr fp n,
        let lane := F.thread (wp t) l
        X.ev wr = .own lane (lane,writeAt (F.lane (wp t) l) lane j v) 0 (.acc ⟨fp,.write .weak n⟩) →
        P wr rd

def Last (X : Exec (ids (Thread k) Nat Nat Loc) E) (wr rd : E) :=
  ∀ y, X.Writes y → ¬X.IsInit y → X.Overlap y wr → y ≠ wr →
    X.Cause y wr ∨ X.Cause rd y

def Delivery (F : Soft.Family k runs c r I) (X : Exec (ids (Thread k) Nat Nat Loc) E) :=
  Transfers F X (fun wr rd => X.Cause wr rd ∧ Last X wr rd)

structure Publication (F : Soft.Family k runs c r I) (X : Exec (ids (Thread k) Nat Nat Loc) E) : Prop where
  only : ∀ x, X.Writes x → ¬X.IsInit x → (∀ l ∈ X.fp x, X.space l = .global) → Sole X x
  sender : Delivery F X

theorem global_byte {l : Loc} {a : Nat} (space : X.space = d.V.spaceOf)
    (loc : k.allocLoc 1 a = some l) : X.space l = .global := by
  obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte loc
  rw [space]; rfl

theorem Publication.stat (pub : Publication F X) (H : Setup k d)
    (exe : (k.prog d).Executes runs X) (wf : X.WF) (hr : r < rows k) (hh : h < 64) :
    Final k X (Arr.lse.addr k + 4*(64*r+h)) 4 (F.lane 0 h).last.lse := by
  have valid := F.valid 0 (by decide) _ hh
  have who : (F.thread 0 h).2.val = h := by rw [F.index _ (by decide) _ hh]; omega
  have ht : (F.thread 0 h).2.val < 64 := by omega
  obtain ⟨x,hx,eq⟩ := (valid.endSites.stats ht).2.stat (valid.facts.lse_width ht)
  have atRun := valid.stats.hit hx
  rw [eq] at atRun
  have own : ownAt runs (F.thread 0 h) ((F.lane 0 h).stats.pos 11) 0 0 = some
      (.acc ⟨(wordsAt k (Arr.lse.addr k+4*(64*r+(F.thread 0 h).2.val)) 4 1).flatten,
        .write .weak (F.lane 0 h).last.lse⟩) := by rw [ownAt,atRun]; rfl
  obtain ⟨wr,ev⟩ := exe.own_event own
  have unique : Sole X wr := by
    refine pub.only wr (by rw [Exec.Writes,Exec.acc?,ev]; rfl)
      (by rintro ⟨_,_,he⟩; rw [ev] at he; cases he) ?_
    intro l hl
    rw [Exec.fp,ev] at hl
    obtain ⟨_,_,atByte⟩ := Soft.stat_inside (which := .lse) H (.inr rfl) hr ht hl
    exact global_byte (d := d) (by rw [exe.space]; rfl) atByte
  have fin := valid.facts.final H wf (by rw [exe.space]; rfl) hr ht ev unique
  rw [who] at fin
  exact fin

theorem vector (F : Soft.Family k runs c r I) (exe : (k.prog d).Executes runs X)
    (hb : b < 2) (hj : j < 4) (hh : h < 64) (hv : v < 8) :
    let t := F.thread b h
    ∃ wr, X.ev wr = .own t (t,writeAt (F.lane b h) t j v) 0
      (.acc ⟨smBytesAt c (dest ((I+tiles k r-1)%3) (64*b+h) j v) 16,.write .weak (F.vectors b j h v)⟩) := by
  have valid := F.valid _ hb _ hh
  obtain ⟨x,hx,_,eq⟩ := (valid.outSites.batches j hj).write v hv
  have atRun := valid.output.hit hx
  rw [eq] at atRun
  refine exe.own_event (j := 0) ?_
  rw [ownAt,writeAt,atRun]
  simp only [vectorRecord,F.block _ hb _ hh,F.index _ hb _ hh]
  rfl

theorem sender (F : Soft.Family k runs c r I) (hb : b < 2) :
    ∃ h < 64, wp (F.thread 0 h) = b ∧ elected (F.thread 0 h) := by
  let h := 32*b+k.leader c b full%32
  have hh : h < 64 := by unfold h; omega
  have warp : wp (F.thread 0 h) = b := by rw [F.warp (by decide) hh]; unfold h; omega
  refine ⟨h,hh,warp,?_⟩
  unfold elected ln
  rw [warp,F.block 0 (by decide) h hh,F.index 0 (by decide) h hh]
  unfold h; omega

end Lachesis.SparseAttention.Output
