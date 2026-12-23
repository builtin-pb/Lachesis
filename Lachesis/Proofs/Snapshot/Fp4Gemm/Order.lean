import Proofs.Snapshot.Fp4Gemm.Beats

/-! # A tape passes its places in order -/
namespace Lachesis.Static
open Flow Warp Project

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

/-- The slots before a place. -/
def upTo (p : Spot) (τ : List Slot) : Nat := τ.findIdx fun c => decide (c.spot = p)

theorem upTo_le {p : Spot} {τ : List Slot} : upTo p τ ≤ τ.length := List.findIdx_le_length

theorem upTo_none {p : Spot} {τ : List Slot} (no : ¬∃ a ∈ τ, a.spot = p) : upTo p τ = τ.length :=
  List.findIdx_eq_length.mpr fun a ha => decide_eq_false fun e => no ⟨a,ha,e⟩

theorem upTo_lt {p : Spot} {τ : List Slot} (h : τ.Pairwise fun a b => a.spot < b.spot) {m : Nat} {c : Slot} (hc : τ[m]? = some c)
    (has : ∃ a ∈ τ, a.spot = p) : m < upTo p τ ↔ c.spot < p := by
  have found : upTo p τ < τ.length := List.findIdx_lt_length.mpr (by simpa using has)
  have spot : (τ[upTo p τ]'found).spot = p := 
    of_decide_eq_true (List.findIdx_getElem (w := found))
  have := (sorted_index h hc (List.getElem?_eq_getElem found)).1
  rw [spot] at this; exact this.symm

/-- Two lanes that meet alike have met as often when they come to one place. -/
theorem upTo_alike {p : Spot} {τ τ' : List Slot} (h : τ.Pairwise fun a b => a.spot < b.spot) (h' : τ'.Pairwise fun a b => a.spot < b.spot)
    (has : (∃ a ∈ τ, a.spot = p) ↔ ∃ a ∈ τ', a.spot = p) {m m' : Nat} {c c' : Slot} (hc : τ[m]? = some c) (hc' : τ'[m']? = some c')
    (same : c.spot = c'.spot) (lt : m < upTo p τ) : m' < upTo p τ' := by
  by_cases some' : ∃ a ∈ τ, a.spot = p
  · exact (upTo_lt h' hc' (has.mp some')).mpr (same ▸ (upTo_lt h hc some').mp lt)
  · rw [upTo_none fun h => some' (has.mpr h)]; exact (List.getElem?_eq_some_iff.mp hc').1

end Lachesis.Static

namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t t' : Thread ℓ} {win win' : Bool}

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
  ((Host.kind_role t win).placed ℓ t.2.val (pair t)).sorted

/-- What a call leaves is what the role says of its line. -/
theorem tape_reply {c : Slot} (hc : c ∈ tape t win) : c.reply = (c.op.map ((role t win).reply c.spot.pc)).getD [] := by
  obtain ⟨_,_,S,a,_,_,_,_,rfl⟩ := tape_slot hc
  simp only [Entry.slot,(S.one a.pc).1,Role.config]

/-- Every slot is an entry of one of the role's legs. -/
theorem tape_leg {c : Slot} (hc : c ∈ tape t win) : ∃ l ∈ (role t win).legs.logs, ∃ a ∈ l.log, c.op = a.op ∧ c.spot.pc = a.pc := by
  obtain ⟨l,_,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
  obtain ⟨pc,_,_,_,_,mem⟩ := S.one a.pc
  exact ⟨l,mem,a,ha,rfl,pc⟩

theorem tape_turn {c : Slot} (hc : c ∈ tape t win) : c.spot.i ≤ turns ℓ (pair t) := by
  obtain ⟨_,_,S,a,_,_,_,_,rfl⟩ := tape_slot hc
  obtain ⟨_,turn,_,le,_⟩ := S.one a.pc
  exact turn.trans_le le

end Lachesis.Fp4
