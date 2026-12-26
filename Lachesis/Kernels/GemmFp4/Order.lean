import Kernels.GemmFp4.Beats

/-! # A tape passes its places in order -/
namespace Lachesis.Static
open Flow Warp

theorem sorted_index {τ : List Slot} (h : τ.Pairwise fun a b => a.spot < b.spot) {m n : Nat} {a b : Slot} (ha : τ[m]? = some a)
    (hb : τ[n]? = some b) : (a.spot < b.spot ↔ m < n) ∧ (a.spot = b.spot ↔ m = n) := by
  obtain ⟨la,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lb,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have up := List.pairwise_iff_getElem.mp h
  rcases lt_trichotomy m n with lt | rfl | gt
  · have := up m n la lb lt
    exact ⟨⟨fun _ => lt,fun _ => this⟩,⟨fun e => (Spot.irrefl _ (e ▸ this)).elim,fun e => by omega⟩⟩
  · exact ⟨⟨fun l => (Spot.irrefl _ l).elim,fun l => by omega⟩,by simp⟩
  · have := up n m lb la gt
    exact ⟨⟨fun l => (Spot.irrefl _ (Spot.trans l this)).elim,fun l => by omega⟩,⟨fun e => (Spot.irrefl _ (e ▸ this)).elim,fun e => by omega⟩⟩

def rising : List Nat → Bool
  | a :: b :: l => decide (a < b) && rising (b :: l)
  | _ => true

theorem rising.sorted {l : List Nat} (h : rising l) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact List.pairwise_singleton _ _
    | cons b l =>
      simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
      have := ih h.2
      refine List.pairwise_cons.mpr ⟨fun c hc => ?_,this⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp this).1 c hc)

end Lachesis.Static
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t t' : Thread ℓ} {win win' : Bool}


section
set_option maxRecDepth 100000
theorem Role.Ok.rises {r : Role} (ok : r.Ok) : (r.legs.logs.all fun l => rising (l.log.map (·.pc))) = true := by
  by_roles ok

end
theorem slots_rise {l : Leg} (h : rising (l.log.map (·.pc))) (place : Nat → Spot) (up : ∀ p q, p < q → place p < place q)
    (cfg : Config) (ρ : Valuation) : (l.slots place cfg ρ).Pairwise fun a b => a.spot < b.spot := by
  have := rising.sorted h
  rw [List.pairwise_map] at this
  rw [Leg.slots,List.pairwise_map]
  exact this.imp fun lt => up _ _ lt

theorem Role.Ok.placed {r : Role} (ok : r.Ok) (ℓ : KLaunch) (tid z : Nat) : (r.nest ℓ tid z).Placed := by
  have rises := List.all_eq_true.mp ok.rises
  have rise {l : Leg} (m : l ∈ r.legs.logs) := rises l m
  have at' {part i sub k p q : Nat} (h : p < q) : (⟨part,i,sub,k,p⟩ : Spot) < ⟨part,i,sub,k,q⟩ := by rw [Spot.lt_def]; dsimp only; omega
  have body (i k : Nat) : ∃ l ∈ r.legs.logs, ∃ cfg ρ, (r.nest ℓ tid z).body i k = l.slots (⟨1,i,1,k,·⟩) cfg ρ := by
    simp only [Role.nest]
    split
    · exact ⟨_,by simp [Legs.logs],_,_,rfl⟩
    split
    · exact ⟨r.legs.more,by simp [Legs.logs],_,_,rfl⟩
    · exact ⟨r.legs.final,by simp [Legs.logs],_,_,rfl⟩
  have after (i : Nat) : ∃ l ∈ r.legs.logs, ∃ cfg ρ, (r.nest ℓ tid z).after i = l.slots (⟨1,i,2,0,·⟩) cfg ρ := by
    simp only [Role.nest]
    split
    · exact ⟨r.legs.after,by simp [Legs.logs],_,_,rfl⟩
    · exact ⟨r.legs.last,by simp [Legs.logs],_,_,rfl⟩
  have spot {l : Leg} {place : Nat → Spot} {cfg : Config} {ρ : Valuation} {c : Slot} (hc : c ∈ l.slots place cfg ρ)
      (same : ∀ p, (place p).pc = p) : c.spot = place c.spot.pc := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    simp only [Entry.slot,same]
  refine ⟨fun c hc => ?_,fun i c hc => spot hc fun _ => rfl,fun i k c hc => ?_,fun i c hc => ?_,fun c hc => ?_,?_⟩
  · rw [spot hc fun _ => rfl]
  · obtain ⟨l,_,_,_,e⟩ := body i k
    rw [e] at hc; exact spot hc fun _ => rfl
  · obtain ⟨l,_,_,_,e⟩ := after i
    rw [e] at hc; exact spot hc fun _ => rfl
  · rw [spot hc fun _ => rfl]
  · rintro xs (rfl | ⟨i,rfl⟩ | ⟨i,k,rfl⟩ | ⟨i,rfl⟩ | rfl)
    · exact slots_rise (rise (by simp [Legs.logs])) _ (fun _ _ => at') _ _
    · exact slots_rise (rise (by simp [Legs.logs])) _ (fun _ _ => at') _ _
    · obtain ⟨l,m,_,_,e⟩ := body i k
      rw [e]; exact slots_rise (rise m) _ (fun _ _ => at') _ _
    · obtain ⟨l,m,_,_,e⟩ := after i
      rw [e]; exact slots_rise (rise m) _ (fun _ _ => at') _ _
    · exact slots_rise (rise (by simp [Legs.logs])) _ (fun _ _ => at') _ _

/-- **A thread passes its places in order.** -/
theorem tape_sorted (t : Thread ℓ) (win : Bool) : (tape t win).Pairwise fun a b => a.spot < b.spot :=
  ((Contract.kind_role t win).placed ℓ t.2.val (pair t)).sorted

end Lachesis.GemmFp4
