import Kernels.TopkMask.RadixCarry

/-! # The partial vote

For a single store that has actually issued, only that lane's
preceding one or two reads are used. No lane is assumed to reach
the barrier after voting. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j u : Nat} {A : Crew T κ c i}
  {E F : H.E} {x y : Ev (Option Nat × Loc)}

def TestReads (A : Crew T κ c i) (d j : Nat) : Prop :=
  ∀ {pc pos : Nat} {z : Record} {x : Ev (Option Nat × Loc)},
    pos < (if j = 255 then 1 else 2) → ((A.body j).segment d 23)[pos]? = some (pc,z) →
    (z.own[0]?).bind (·[0]?) = some x → ∃ e, Nonempty ((A.body j).At d 23 pc e x)

theorem reads_before (hj : j < 1024) (issued : (A.body j).At d 23 572 E x) :
    j < 256 ∧ A.TestReads d j := by
  have lane := A.lane j hj
  have pos := (A.cells d j).vote_position (t := A.thread j) (i := i)
    (phase := ((T (A.thread j)).seq.atRow i).phase) (d := d) issued.hit
  rw [lane] at pos
  refine ⟨pos.1,?_⟩
  intro pc k z e earlier hit own
  have lt : k < issued.j := by omega
  obtain ⟨a,ha,_⟩ := issued.prior issued.hd issued.hb hit own
    (by unfold Row.index Row.offset; omega)
  exact ⟨a,ha⟩

theorem vote_reads (clean : ¬H.X.Failed) (between : A.Between)
    (ready : A.Ready d 22) (hj : j < 256) (reads : A.TestReads d j) :
    (A.cells d j).VoteReads H.X (A.sums d) (A.pair d 1) j := by
  have lane := A.lane j (by omega)
  have get := (A.cells d j).vote_reads i ((T (A.thread j)).seq.atRow i).phase d (A.active hj)
  rw [lane] at get
  refine ⟨opening clean between (ready.mono (by decide)) (by omega) (by decide),?_,?_⟩
  · let v := (A.cells d j).election.self
    obtain ⟨_,⟨read⟩⟩ := reads (pos := 0) (by split <;> decide) get.1
      (x := .acc ⟨Scan.word (A.thread j) j,.read .weak .ret (v.1.own 0)⟩) rfl
    exact scan_read (v := v) clean (between.writers d) ready hj hj le_rfl (.inr ⟨rfl,rfl⟩) read
  · intro near
    let v := (A.cells d j).election.other
    obtain ⟨_,⟨read⟩⟩ := reads (pos := 1) (by rw [ite_eq_right near]; decide) (get.2 near)
      (x := .acc ⟨Scan.word (A.thread j) (j+1),.read .weak .ret (v.1.own 0)⟩) rfl
    exact scan_read (v := v) clean (between.writers d) ready (by omega : j+1 < 256)
      hj le_rfl (.inr ⟨rfl,rfl⟩) read

theorem one_writer (clean : ¬H.X.Failed) (between : A.Between)
    (ready : A.Ready d 22) (bounds : ∀ j < 256, A.sums d 0 j ≤ maxGlobal)
    (hj : j < 1024) (hu : u < 1024)
    (left : (A.body j).At d 23 572 E x) (right : (A.body u).At d 23 572 F y) : j = u := by
  have test (k : Nat) (hk : k < 1024) {a : H.E} {z : Ev (Option Nat × Loc)}
      (store : (A.body k).At d 23 572 a z) :
      (A.cells d k).VoteReads H.X (A.sums d) (A.pair d 1) (A.thread k).2.2.val := by
    obtain ⟨lt,before⟩ := reads_before hk store
    rw [A.lane k hk]
    exact vote_reads clean between ready lt before
  have scan := scanning clean (between.writers d) ready
  have eq := scan.one_writer (t := A.thread j) (u := A.thread u) (i := i) (phase := 0) (d := d) H.ok bounds
    (test j hj left) (List.mem_of_getElem? left.hit)
    (test u hu right) (List.mem_of_getElem? right.hit)
  exact (A.lane j hj).symm.trans (eq.trans (A.lane u hu))

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.one_writer
