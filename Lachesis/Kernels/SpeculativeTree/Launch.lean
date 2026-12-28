import Kernels.SpeculativeTree.Grid
import Kernels.AllReduce.Walk

/-! # The prologue added by the stream and entry into the actual kernel -/

namespace Lachesis.SpeculativeTree
open Front Exec Flow AllReduce
variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}

def startWait : StepOut (Option Nat × Loc) := ⟨[[.asyncWait .start]], []⟩

namespace History
variable (H : History S ds n calls) {t : S.Thread}

include H in
theorem prologue (t : S.Thread) :
    (S.launches[t.1].prereqs.isEmpty && S.launches[t.1].inFlight.isEmpty) = true ↔
      t.1.val = 0 := by
  obtain ⟨κ,u⟩ := t
  change (S.launches[κ.val].prereqs.isEmpty && S.launches[κ.val].inFlight.isEmpty) = true ↔ κ.val = 0
  obtain ⟨_,_,_,_,_,_,hp,hf,_⟩ := H.stream.at_index κ.isLt
  rw [hp, hf, Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff,
    ← List.length_eq_zero_iff, ← List.length_eq_zero_iff, List.length_range, List.length_range']
  omega

include H in
theorem launch_code (t : S.Thread) :
    let body := S.launches[t.1].d.body
    if t.1.val = 0 then (S.prog.env t).code = body ∧ (S.prog.env t).start.pc = 0
    else (S.prog.env t).code = body ++ [(none,.asyncWait .start),(none,.bra 0)] ∧
      (S.prog.env t).start.pc = body.length := by
  have hh := H.prologue t
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  by_cases h : κ.val = 0
  · have := hh.mpr h
    simp only [this, h, ↓reduceIte]
    exact ⟨rfl,rfl⟩
  · have := mt hh.mp h
    simp only [this, h, ↓reduceIte]
    exact ⟨rfl,rfl⟩

include H in
theorem text (t : S.Thread) {line : Nat → Flow.Line} {N : Nat}
    (body : S.launches[t.1].d.body = (List.range N).map line) :
    OfText (S.prog.env t) line N 0 := by
  refine ⟨fun {pc} hp => ?_,?_⟩
  · have h : pc < N := Nat.blt_eq.mp hp
    have hc := H.launch_code t
    dsimp only at hc
    split at hc
    · rw [hc.1, body, List.getElem?_map, List.getElem?_range h, Option.map_some]
    · rw [hc.1, body, List.getElem?_append_left (by simpa)]
      simp [h]
  · have he : S.launches[t.1].ℓ.clusters.rank t.2.1.val = 0 := by
      change Clusters.rank ⟨_, S.launches[t.1.val].ℓ.cluster⟩ _ = 0
      rw [(H.stream.at_index t.1.isLt).2.2.2.2.1]
      exact Clusters.rank_one _ _
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> change S.launches[κ].ℓ.clusters.rank c.val * PTX.ctaSharedWindow = 0 <;>
      rw [show S.launches[κ].ℓ.clusters.rank c.val = 0 from he, Nat.zero_mul]

include H in
theorem beginAt {allow : StepOut (Option Nat × Loc) → Prop}
    {T : Track (S.prog.env t) allow} {b : Regs}
    (start : T.state 0 = (S.prog.env t).start) (init : Knows (S.prog.env t).start b) :
    T.Walk 0 (if t.1.val = 0 then 0 else 2) 0 0 b (if t.1.val = 0 then [] else [(0,startWait)]) := by
  have hc := H.launch_code t
  dsimp only at hc
  by_cases first : t.1.val = 0
  · rw [ite_eq_left first, ite_eq_left first]
    rw [ite_eq_left first] at hc
    apply Track.Walk.beginAt
    rw [start]
    exact ⟨hc.2, rfl, init, trivial⟩
  rw [ite_eq_right first, ite_eq_right first]
  rw [ite_eq_right first] at hc
  obtain ⟨code,pc⟩ := hc
  have l₀ : (S.prog.env t).code[(T.state 0).pc]? = some (none,.asyncWait .start) := by
    rw [start,pc,code,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  obtain ⟨_,_,eq⟩ := T.took l₀ ⟨.all,.all,_,_,rfl⟩
  have eq₀ : some (startWait,(T.state 0).adv) = _ := eq
  obtain ⟨hr₀,hz₀⟩ := Prod.mk.inj (Option.some.inj eq₀)
  have l₁ : (S.prog.env t).code[(T.state 1).pc]? = some (none,.bra 0) := by
    rw [← hz₀,start]
    change _[(S.prog.env t).start.pc + 1]? = _
    rw [pc,code,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨_,_,eq⟩ := T.took l₁ ⟨.all,.all,_,_,rfl⟩
  have eq₁ : some ((⟨[],[]⟩ : StepOut (Option Nat × Loc)),{T.state 1 with pc := 0}) = _ := eq
  obtain ⟨hr₁,hz₁⟩ := Prod.mk.inj (Option.some.inj eq₁)
  have last : T.state 2 = {(S.prog.env t).start.adv with pc := 0} := by
    change T.state (1+1) = _
    rw [← hz₁,← hz₀,start]
  refine ⟨.silent (.act .nil (fun he => by cases l₀.symm.trans he) hr₀.symm)
    (fun he => by cases l₁.symm.trans he) hr₁.symm,?_⟩
  rw [last]
  exact ⟨rfl,rfl,init,trivial⟩

end History
end Lachesis.SpeculativeTree
