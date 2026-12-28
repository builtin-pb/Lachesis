import Kernels.FA4SplitContext.Contract
import Kernels.FA4SplitContext.Text
import Kernels.FA4SplitContext.ExistsReplay

/-! # A complete run of the three launches

The host places three maps. The forward kernel also reads maps from its
workspace. Their widths are a property of reachable prefixes, supplied by
the safety induction. No map content is added to the contract. -/

namespace Lachesis.Front.Launches
open Exist
variable {S : Launches}

/-- Launches.hosted with the static opcode check used by the workspace replay. -/
private theorem stagedHost (one : ∀ k : Fin S.launches.length, Alone S.launches[k])
    (order : ∀ (k : Nat) (g : Launched), S.launches[k]? = some g → ∀ p, p ∈ g.prereqs ∨ p ∈ g.inFlight → p < k)
    (maps : GatedDelta.Serial.PlacedMaps S.prog) :
    GatedDelta.Serial.Hosted S.prog := by
  have prereq {t u : Thread S} (h : Exist.Prereq S.prog t u) : t.1.val ∈ S.launches[u.1].prereqs ∨ t.1.val ∈ S.launches[u.1].inFlight := by
    obtain ⟨k, c, i⟩ := t
    obtain ⟨k', c', i'⟩ := u
    simpa [Exist.Prereq, prog, host] using h
  have word {l : Loc} (k) (h : ∀ j b, l ≠ .heap j b) : S.host.byte (some k, l) = (some k, l) := by
    cases l <;> first | rfl | exact (h _ _ rfl).elim
  have meet (t : Thread S) (μ n) : ∃ c w, (S.prog.env t).meet μ n = (some t.1.val, .meet c w μ n) := by
    rw [env_own t]
    refine ⟨t.2.1, t.2.2 / 32, ?_⟩
    change (some t.1.val, (late _ _).meet μ n) = _
    unfold late
    split <;> rfl
  refine ⟨fit one, peers_flat, fun t u μ ν n m h => ?_, fun t u h => ?_, fun t u h => ?_, fun t u _ => ?_, maps⟩
  · obtain ⟨c, w, h1⟩ := meet t μ n
    obtain ⟨c', w', h2⟩ := meet u ν m
    rw [h1, h2] at h ⊢
    rwa [word _ (by rintro _ _ ⟨⟩), word _ (by rintro _ _ ⟨⟩)] at h
  · exact order u.1 _ (List.getElem?_eq_getElem u.1.isLt) _ (prereq h)
  · have hp := prereq h
    have code : (S.prog.env u).code = (late S.launches[u.1] ((own S.launches[u.1]).env u.2)).code := by
      rw [env_own u]; rfl
    have entry : (S.prog.env u).entry = (late S.launches[u.1] ((own S.launches[u.1]).env u.2)).entry := by
      rw [env_own u]; rfl
    rw [Exist.Env.firstEvent, code, entry]
    unfold late
    split
    · rename_i he
      simp only [Bool.and_eq_true, List.isEmpty_iff] at he
      replace hp : t.1.val ∈ S.launches[u.1].prereqs ∨ t.1.val ∈ S.launches[u.1].inFlight := hp
      rw [he.1, he.2] at hp
      simp at hp
    · generalize (own S.launches[u.1]).env u.2 = e
      have line : (startAfter e).code[e.code.length]? = some (none, .asyncWait .start) := by simp [startAfter]
      have le : Exist.quietLines (startAfter e).code ≤ e.code.length := by
        by_contra lt
        obtain ⟨_, _, _, h⟩ := Exist.quietLines_alu (not_le.mp lt)
        cases line.symm.trans h
      rw [show max (startAfter e).entry (Exist.quietLines (startAfter e).code) = e.code.length from max_eq_left le]
      exact line
  · rw [env_own t]
    intro rs s h fine ex
    have ren : Pair.Renames (fun l => (some t.1.val, l)) (late S.launches[t.1] ((own S.launches[t.1]).env t.2)).pair
        (S.prog.env t).pair := by
      have := pair_own t
      unfold late
      split <;> exact this
    obtain ⟨rs, h', rfl⟩ := (Rename.run ren).mp h
    obtain ⟨r, hr, hx⟩ := (late_ends ((one t.1).ends t.2)).exit h' (fun r hr => Exist.fails_map.symm.trans (fine _ (List.mem_map_of_mem hr))) ex
    refine ⟨_, List.mem_map_of_mem hr, ?_⟩
    simp only [StepOut.map, ← List.map_flatten]
    exact List.mem_map_of_mem (f := Ev.map _) hx

end Lachesis.Front.Launches

namespace Lachesis.FA4SplitContext
open Front

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem bodies :
    ∀ d ∈ programs, checks d ∧
      d.body.all (fun p => match p.2 with
        | .cpBulk _ _ _ _ _ _ cm _ => cm.isNone
        | .cpFenceProxy .. => false
        | _ => true) = true := by
  intro d hd
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem placed {S : Launches} (ha : S.Admits programs) : GatedDelta.Serial.PlacedMaps S.prog := by
  intro _ _ _ _ _ _ t s _
  have ck := (bodies _ (ha.2.1 _ (List.getElem_mem t.1.isLt)).1).2
  have code : (S.prog.env t).code =
      (Launches.late S.launches[t.1] ((Launches.own S.launches[t.1]).env t.2)).code := by
    rw [Launches.env_own t]; rfl
  constructor
  · intro g a b line
    rw [code] at line
    rcases Launches.late_mem (List.mem_of_getElem? line) with h | h | h
    · cases List.all_eq_true.mp ck _ h
    · cases h
    · cases h
  · intro g dw sw dst src sz mb cm group line
    rw [code] at line
    rcases Launches.late_mem (List.mem_of_getElem? line) with h | h | h
    · exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ck _ h)
    · cases h
    · cases h

theorem runs_of_safe {S : Launches} (hc : Contract S programs) (ha : S.Admits programs)
    (widths : MapWidths S) (safe : S.prog.Safe) : Realizable S.prog := by
  obtain ⟨c,p,f,a,hl,_,h⟩ := hc
  have elements : ∀ g ∈ S.launches, Realizable.Elements g.ℓ := by
    intro j hj x hx ax hax
    rw [hl] at hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · rw [h.prepare.2.2.2] at hx; cases hx
    · rw [h.maps] at hx
      simp only [Call.maps,Call.view,List.map_cons,List.map_nil,List.zipIdx_cons,List.zipIdx_nil,
        List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> (cases hax; exact (by decide : 2 ≤ 16))
    · rw [h.combine.2.2.2] at hx; cases hx
  have plain : ∀ j ∈ S.launches, j.multi = [] ∧ j.memory = id := by
    intro j hj
    rw [hl] at hj
    obtain ⟨_,_,_,one,mem,_⟩ := h.device j hj
    exact ⟨one,mem⟩
  have dec : ∀ d ∈ programs, ∃ text, decodeKernelText text (dependent := true) = .ok d := by
    intro d hd
    simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl
    exacts [⟨_,scheduler.decoded⟩, ⟨_,forward.decoded⟩, ⟨_,combine.decoded⟩]
  have alone : ∀ k : Fin S.launches.length, Launches.Alone S.launches[k] := by
    intro k
    have hk := List.getElem_mem k.isLt
    obtain ⟨hd,adm,_⟩ := ha.2.1 _ hk
    obtain ⟨_,read⟩ := dec _ hd
    refine .of_decoded read adm (bodies _ hd).1 (elements _ hk) ?_
    rw [(plain S.launches[k] hk).2]
    exact fun _ _ _ _ eq => eq
  have H := Launches.stagedHost alone (fun k g h p hp =>
    hp.elim (fun hp => ((ha.2.2 k g h).1 p hp).1) fun hp => ((ha.2.2 k g h).2 p hp).1) (placed ha)
  refine H.realizable (GatedDelta.Serial.keep H widths ?_) safe
  intro t
  have ht := List.getElem_mem t.1.isLt
  obtain ⟨hd,adm,_⟩ := ha.2.1 _ ht
  obtain ⟨_,read⟩ := dec _ hd
  exact ⟨Exist.Cluster.frame (.of_text read) adm.tiles adm.even (elements _ ht),plain _ ht⟩

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.runs_of_safe
