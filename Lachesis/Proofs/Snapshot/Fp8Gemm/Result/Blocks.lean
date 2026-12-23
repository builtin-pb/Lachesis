import Proofs.Snapshot.Fp8Gemm.Result.Chain
import Proofs.Snapshot.Fp8Gemm.Result.Steps

/-! # Every multiply's result is a running sum, and the last of a visit a whole one

`blocks` is the second conjunct of `Output`. `sums` is what its first conjunct asks of the multiplies: once
the epilogue has finished a visit, the visit's last multiply has added all `K` terms, `count` iterations of four groups
of 32. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Iterations Prologue Defined.Tile

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32}

/-- **The last multiply of a finished visit has summed all `K` terms of its block.** -/
theorem sums (F : Cells.Full v win) : SumsOf v win := by
  intro u m i k q r n w f ends fin two half issue iw ww tiled
  -- the epilogue waited for the multiply warp's commit, past its loop
  have four := Cells.drainer_four (h := h) (u := u)
  obtain ⟨k₁,done⟩ := ends (Cells.drainer h u) rfl four
  obtain ⟨j,_,back⟩ := done.back (p := 1402) F.real (Cells.follows _) (Cells.epilogue h four)
    (List.all_eq_true.mp Cells.paths (1402,1852) (by decide)) (by decide) le_rfl (by decide)
  obtain ⟨g,pos,hg⟩ := back.fence F.total Cells.load_fence
  obtain ⟨m',k₂,_,_,lead',yes',com,_⟩ := Cells.received F four ⟨j,back,pos,hg⟩
  obtain rfl := Cells.leads_same h fin.lead lead' fin.won yes'
  have role := Cells.multiplier fin.lead.warp
  let W : Mma.Worker v win m := (workers F m.1).multiply m rfl role fin.lead.lead
  have lt := fin.here.ahead com role (by decide) Cells.tails.1
  obtain ⟨p,_,s⟩ := stepped W fin.here.visit fin.here.live (j := 3) fin.here.line
  obtain ⟨k₃,last⟩ := last_step W fin.won fin.here.visit (by rw [fin.here.line]; unfold Mma.marked; decide) lt com.live.le
    (by rw [com.line]; decide)
  have c := positive h
  have top := fin.after ⟨last.within,last.live,last.at_.pc⟩ (List.mem_map.mpr ⟨_,factor (slice _),rfl⟩)
  have : ¬p < 4*Iterations.count ℓ-1 := fun early => (s.order last early).not_ge top
  have small := s.small
  have sum := chain F fin.lead fin.won two half s issue iw ww
  have tile := tiled (Cells.drainer h u) rfl four
  rw [(Full.out F).same_site (Cells.together h fin.lead.pair) role (Cells.epilogue h four) fin.here.visit fin.here.live.le done.visit done.live.le,tile] at sum
  refine ⟨p+1,?_,sum⟩
  have trips : Iterations.count ℓ = (K ℓ+127)/128 := by rw [Iterations.count,h.trip_counts.2.2]
  omega

/-- **Every multiply's result is a running sum.** -/
theorem blocks (F : Cells.Full v win) (w u : E) (dst : Nat) (shape : Nat × Nat) (ww : G.Writes w)
    (issued : G.Issued w u (.mma dst shape)) : ∃ m n q, Summed ℓ program G m n q w := by
  obtain ⟨t,k,z,W,i,q,s,two,lead,iw,issue⟩ := issued_step F issued
  exact ⟨_,_,_,chain F lead s.at_.words.1 two rfl s issue iw ww⟩

end Lachesis.Gemm.Result
