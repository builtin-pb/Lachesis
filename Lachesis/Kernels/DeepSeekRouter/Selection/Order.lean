import Kernels.DeepSeekRouter.Handoff
import Kernels.DeepSeekRouter.Selection.Address

/-! # Packed reads precede any overlapping cluster writes

This argument is before the addresses in the tile loop have been
justified. For any such write, the acquire preceding it forces the
packed reader through its first release. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j k b : Nat} {v : Val} {a : Access Location Empty .thread}
    {e f : H.E} {l : Location} (D : Watch H)

include D in
private theorem after_round {ls : List Location} {sem : Strength Wr} {w : Nat}
    (hu : u.1.val = 1) (active : slot t < 8*rows A.ℓ) (half : b = 0 ∨ b = 2)
    (hf : H.X.ev f = .own u (u,j) 0 (.acc ⟨ls,.write sem w⟩))
    (hl : l ∈ spanBytes A.ℓ .packed (4*slot t+b) 2) (mem : H.X.In f l) :
    (D.view u hu).d.arrived u A.ℓ + 1 < j := by
  have bound : 4*slot t+b+2 ≤ Arr.packed.bytes g A.ℓ := by
    change _ ≤ 4*(8*rows A.ℓ);omega
  have ge : (D.view u hu).d.arrived u A.ℓ ≤ j := by
    by_contra! early
    have init := (D.leading hu hf rfl early).2
    cases init with
    | zero =>
      rw [In,Region.fp hf] at mem
      have bad := Region.space H mem
      rw [Producer.global_of_mem H hl] at bad
      cases bad
    | weight live =>
      have less : 2*slot u+2 ≤ Arr.weight.bytes g A.ℓ := by change _ ≤ 2*(8*rows A.ℓ);omega
      rw [In,H.array_fp less hf] at mem
      cases (H.overlap bound less hl mem).1
  exact lt_of_not_ge ((D.view u hu).nondata (D.has hu hf rfl) rfl ge)

theorem packed_order (ht : t.1.val=1) (hu : u.1.val=1)
    (active : slot t < 8*rows A.ℓ) (half : b=0 ∨ b=2)
    (early : i < (D.view t ht).d.arrived t A.ℓ)
    (he : H.X.ev e = .own t (t,i) 0
      (.acc ⟨arrayBytes (S:=S) A.ℓ t .packed (4*slot t+b) 2,.read .weak .ret v⟩))
    (hf : H.X.ev f = .own u (u,j) k (.acc a)) (no : a.op.obj=false) (wf : H.X.Writes f)
    (overlap : H.X.Overlap e f) : H.X.Cause e f := by
  obtain ⟨l,hl,mem⟩ := overlap
  have bound : 4*slot t+b+2 ≤ Arr.packed.bytes g A.ℓ := by
    change _ ≤ 4*(8*rows A.ℓ);omega
  have atByte : l ∈ spanBytes A.ℓ .packed (4*slot t+b) 2 := by rw [← H.array_fp bound he];exact hl
  obtain ⟨rfl,ls,sem,w,rfl⟩ := D.global_write hu hf no wf mem (Producer.global_of_mem H atByte)
  have late := D.after_round hu active half hf atByte mem
  have pub := D.everyone hu hf late
  have ar := ((D.path t).agree _ (pub t ht).lt).trans (congrArg some (D.view t ht).record_arrive)
  have wr := ((D.path u).agree _ (late.trans (D.before hu hf no))).trans
    (congrArg some (D.view u hu).record_wait)
  exact H.round_cause he hf ht hu ar early wr late
    (ad:=H.packed_address ht hu active half he hf ⟨l,hl,mem⟩)

#print axioms packed_order
end Lachesis.Router.Cluster.Watch
