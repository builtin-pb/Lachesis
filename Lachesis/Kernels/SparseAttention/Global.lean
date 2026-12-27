import Kernels.SparseAttention.GlobalWriter

/-! # No array read by the sparse kernel can be changed by that kernel

This holds in an execution up to a stall. It uses truthful parameter
and CLC responses, before identifying any other data sources. -/

namespace Lachesis.SparseAttention.History
open Front Outward

variable {k : KLaunch} {d : KDecoded} {H : History k d} {w : H.E} {l : Loc}

private theorem gridwide (h : H.X.space l = .global) : l.ByteAt none := by
  rw [H.graph.space] at h
  change d.V.spaceOf l = .global at h
  cases l <;> simp [Vars.spaceOf] at h ⊢
  case byte v p b =>
    rcases p with _ | ⟨c,_|t⟩ <;> simp at h ⊢

theorem output (A : CLC.Started H H.start) (hw : H.X.Writes w) (hn : ¬H.X.IsInit w)
    (hl : H.X.In w l) (hb : l.ByteAt none) :
    ∃ b ∈ [Arr.out,.mx,.lse], ∃ i < b.size k, k.allocLoc 1 (b.addr k+i) = some l :=
  (confined A hw hn hl hb).1

theorem outputs (A : CLC.Started H H.start) (w : H.E) (l : Loc)
    (hw : H.X.Writes w) (hn : ¬H.X.IsInit w) (hl : H.X.In w l)
    (hg : H.X.space l = .global) :
    ∃ b ∈ [Arr.out,.mx,.lse], ∃ i < b.size k, k.allocLoc 1 (b.addr k+i) = some l :=
  output A hw hn hl (gridwide hg)

theorem writer (A : CLC.Started H H.start) (hw : H.X.Writes w) (hn : ¬H.X.IsInit w)
    (hl : H.X.In w l) (hg : H.X.space l = .global) : H.Writer w :=
  (confined A hw hn hl (gridwide hg)).2

theorem inputs (A : CLC.Started H H.start) (b : Arr) (kind : b ∈ [Arr.ids,.len,.q,.kv])
    (x : Nat) (inside : b.addr k ≤ x ∧ x < b.addr k + b.size k)
    (w : H.E) (writes : H.X.Writes w) (hit : H.X.In w (Box.hostAt k x)) : H.X.IsInit w := by
  by_contra ni
  have loc := Box.buffer H.setup (H.setup.host.buffers b) inside
  have hb : (Box.hostAt k x).ByteAt none := by
    obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte loc
    rw [eq]; rfl
  obtain ⟨a,ha,i,hi,atOutput⟩ := output A writes ni hit hb
  have distinct : a ≠ b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha kind
    rcases ha with rfl|rfl|rfl <;> rcases kind with rfl|rfl|rfl|rfl <;> nofun
  have apart := H.setup.host.apart a ha b distinct
  have eq := Front.allocLoc_inj atOutput loc
  unfold Apart at apart
  omega

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.inputs
#print axioms Lachesis.SparseAttention.History.writer
