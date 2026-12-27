import Kernels.DeepSeekRouter.Handoff

/-! # Global writes before publication

When any thread has yet to publish, the cluster can only have written
weights. In particular it cannot have used any batch or token capacity.
-/

namespace Lachesis.Router
open Front Exec

theorem Confined.enlarge {Th Cta Clu E : Type} [Inhabited Cta]
    {host : HostProgram Clu (Option Nat × Loc)}
    {X : Exec (ids Th Cta Clu (Option Nat × Loc) host) E}
    {g : Gate} {k : KLaunch} {n m : Nat} (h : Confined k X g n) (le : n ≤ m) :
    Confined k X g m := by
  intro e l wr ni hit space
  obtain ⟨x,hl,hb,b,lt,witness⟩ := h e l wr ni hit space
  refine ⟨x,hl,hb,b,lt.trans_le (Nat.mul_le_mul_left _ ?_),witness⟩
  cases x <;> first | exact le_rfl | exact le | exact Nat.mul_le_mul_right _ le

namespace Cluster.Watch

theorem confined_early {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {T : Producer.Tracks H} (D : Watch H) (E : Producer.Election T)
    (missing : ¬D.Published) : Confined A.ℓ H.X g (capacity A.ℓ) := by
  intro e l wr ni hit space
  obtain ⟨t,i,k,a,ev,no,_⟩ := H.payload ni (.inr wr) hit (.inl (by rw [space];decide))
  by_cases ht : t.1.val = 0
  · obtain ⟨_,mem⟩ := E.data_at D.frame ht ev no hit
    rw [space] at mem
    cases mem with
    | input => simp [Writes,acc?,ev,Op.writes] at wr
    | @emit _ x o n v dst =>
      have bound := dst.bound H ht
      rw [In,H.array_fp bound ev] at hit
      obtain ⟨b,hb,rfl⟩ := mem_span.mp hit
      have lt : o+b < x.bytes g A.ℓ := by omega
      have loc := H.array_loc x _ lt
      rcases dst.output with rfl|rfl|rfl <;> exact ⟨_,by decide,by decide,_,lt,_,loc,rfl⟩
  have lt := (H.coords t).1
  have second : t.1.val = 1 := by omega
  obtain ⟨rfl,ls,sem,v,rfl⟩ := D.global_write second ev no wr hit space
  have init := (D.leading second ev no (D.early second missing ev no)).2
  cases init with
  | zero =>
    rw [In,Region.fp ev] at hit
    rw [Region.space H hit] at space
    cases space
  | weight active =>
    have bound : 2*slot t + 2 ≤ Arr.weight.bytes g A.ℓ := by change _ ≤ 2*(8*rows A.ℓ);omega
    rw [In,H.array_fp bound ev] at hit
    obtain ⟨b,hb,rfl⟩ := mem_span.mp hit
    have less : 2*slot t + b < Arr.weight.bytes g A.ℓ := by omega
    exact ⟨.weight,by decide,by decide,_,less,_,H.array_loc _ _ less,rfl⟩

#print axioms Confined.enlarge
#print axioms confined_early
end Cluster.Watch
end Lachesis.Router
