import Kernels.GatedDelta.SceneOf
import Kernels.GatedDelta.HangDue

/-! # The rounds of the barriers behind the first

A round of a barrier is a `.bar` cue of each member's script. The rounds that a thread has behind it are the cues that it
has passed, so what passes the cue of a round follows each member's arrival at its own cue of that round. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Paths Ledger Protocol
variable {k : KLaunch} {d : KDecoded} {H : History k d}

/-- The rounds of a barrier before the cue `r`. -/
def rounds (S : List Line) (z : Bar) (r : Nat) : Nat := (S.take r).countP fun s => decide (s.2.2.sync = .bar z)

/-- A count of cues before a place, from one place to the next, if only the first may count. -/
theorem countP_step {S : List Line} {p : Line → Bool} {a b : Nat} (le : a ≤ b) (h : ∀ r s, a ≤ r → r < b → S[r]? = some s → p s = true → r = a) :
    (S.take b).countP p = (S.take a).countP p + if a < b ∧ ∃ s, S[a]? = some s ∧ p s = true then 1 else 0 := by
  induction b, le using Nat.le_induction with
  | base => simp
  | succ b le ih =>
    have ih := ih fun r s h1 h2 => h r s h1 (by omega)
    rw [List.take_add_one,List.countP_append,ih]
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · have no : List.countP p S[b]?.toList = 0 := by
        refine List.countP_eq_zero.mpr fun s hs hd => ?_
        have := h b s le (Nat.lt_succ_self b) (Option.mem_toList.mp hs) hd
        omega
      rw [no,Nat.add_zero]; simp only [lt,Nat.lt_succ_of_lt lt]
    · cases hs : S[a]? with
      | none => simp
      | some s => by_cases e : p s = true <;> simp [e]

theorem rounds_step {S : List Line} {z : Bar} {a b : Nat} (le : a ≤ b) (h : ∀ r s, a ≤ r → r < b → S[r]? = some s → s.2.2.sync = .bar z → r = a) :
    rounds S z b = rounds S z a + if a < b ∧ ∃ s, S[a]? = some s ∧ s.2.2.sync = .bar z then 1 else 0 := by
  have := countP_step (p := fun s => decide (s.2.2.sync = .bar z)) le fun r s h1 h2 hs hb => h r s h1 h2 hs (of_decide_eq_true hb)
  simpa only [rounds,decide_eq_true_eq] using this

namespace Scene.Books
variable {σ : Scene H} (B : σ.Books) {t t' : Thread k} {r r' i i' : Nat} {s s' : Line} {x x' : Tree.Item} {z : Bar}

theorem size (t : Thread k) : (σ.tags t).length = (B.halt t).pre.length := by rw [σ.size,B.whole]

/-- The action of a record. -/
theorem at_ (tag : (σ.tags t)[i]? = some (some x)) : B.L.At t i x ∧ x.Good := by
  have lt : i < (B.halt t).pre.length := by rw [← B.size]; exact (List.getElem?_eq_some_iff.mp tag).1
  rcases B.L.whole lt with ⟨no,-⟩ | ⟨y,hy,e,g⟩
  · rw [B.tags,tag] at no; cases no
  · rw [B.tags,tag] at e; cases e; exact ⟨hy,g⟩

/-- A barrier's cue is a round of it. -/
theorem special (A : σ.At t r i s x) (hs : s.2.2.sync = .bar z) : B.L.Special t i x (.bar z) := by
  have fit := A.fits.sync.2
  rw [hs] at fit
  obtain ⟨pc,q,next,h⟩ := fit
  obtain ⟨hx,good⟩ := B.at_ A.tag
  have act := (Tree.ask.inj h).1
  have D := hx.does
  rw [← act] at D
  obtain ⟨p,e,-⟩ := id D
  have rec_ : x.recd = _ := e
  have fine := good.1
  rw [rec_] at fine
  have full := rec_.trans (meetRecord_good fine).2
  obtain ⟨e,he⟩ := σ.here (t := t) (i := i) (p := 2) (j := 0) (z := Ledger.arrival z t.1 x) (by rw [ownAt,σ.item A.tag,full]; rfl)
  obtain ⟨t',i',x',-,hx',sp,ev⟩ := B.L.at_barrier (z := z) (c := t.1) (e := e) (by rw [Exec.In,Exec.fp,he]; exact .head _) (by rintro ⟨_,_,h⟩; rw [he] at h; cases h)
  obtain ⟨rfl,rfl⟩ : t = t' ∧ i = i' := by rcases ev with ev | ev <;> rw [he] at ev <;> simp only [Event.own.injEq,Prod.mk.injEq] at ev <;> exact ⟨ev.1,ev.2.1.2⟩
  have := (hx'.mark (fun _ _ _ _ _ hy => σ.here hy)).2.1
  rw [B.tags,A.tag] at this
  cases this
  exact sp

/-- A round of a barrier behind the first is at its cue, and goes past it. -/
theorem cue (tag : (σ.tags t)[i]? = some (some x)) (sp : B.L.Special t i x (.bar z)) (nz : z ≠ .start) :
    ∃ s, σ.At t (σ.spot t i) i s x ∧ s.2.2.sync = .bar z ∧ σ.spot t i < σ.spot t (i+1) := by
  obtain ⟨pc,arg,e⟩ := sp.own
  obtain ⟨τ,mem,fp⟩ : ∃ τ ∈ x.recd.touches, τ.fp = [.bar t.1 z.id] := by
    rw [e]; exact ⟨⟨none,[.bar t.1 z.id],none,true,_⟩,List.mem_append_left _ (List.mem_filterMap.mpr ⟨Ledger.arrival z t.1 x,by simp,rfl⟩),rfl⟩
  have seen : Seen (.bar t.1 z.id) := by cases z <;> first | exact absurd rfl nz | (show _ ≠ _; decide)
  have here : (.bar t.1 z.id : Loc) ∈ τ.fp := by rw [fp]; exact .head _
  have busy : ¬Idle x := fun idle => idle.2 _ mem _ here seen
  rcases (σ.placed t).fits tag with idle | ⟨s,hs,fit⟩
  · exact (busy idle).elim
  have hb : ∃ z', s.2.2.sync = .bar z' := by
    rcases fit.uses.named _ mem with no | ⟨u,-,name⟩
    · have := no _ here
      cases h : s.2.2.sync <;> rw [h] at this <;> first | exact ⟨_,rfl⟩ | exact (this seen).elim
    · have := name.2.2.2.2 _ here
      unfold Use.Cells at this
      exfalso
      revert this
      dsimp only
      split
      · split <;> rintro ⟨_,_,h⟩
        · obtain ⟨_,_,h⟩ := h; cases h
        · cases h
      · rintro ⟨_,_,h⟩; cases h
      · rintro ⟨_,_,h⟩; cases h
      · rintro ⟨_,_,_,_,h⟩; cases h
      · intro h; obtain ⟨_,_,h⟩ := List.mem_map.mp h; cases h
      · rintro ⟨_,_,_,_,_,_,h⟩; cases h
      · rintro ⟨_,_,_,_,h⟩; cases h
  obtain ⟨z',hb⟩ := hb
  have A : σ.At t (σ.spot t i) i s x := ⟨hs,tag,rfl,fit⟩
  have := (List.cons.inj (sp.now.symm.trans (B.special A hb).now)).1
  cases this
  exact ⟨s,A,hb,((σ.placed t).moves tag hs fun l => by rw [Line.Loose,hb] at l; cases l.1).resolve_left busy⟩

/-- **The rounds behind a thread are the cues behind it.** -/
theorem count (nz : z ≠ .start) : ∀ {i : Nat}, i ≤ (σ.tags t).length → B.L.ahead t z i + rounds (σ.lines t) z (σ.spot t i) = B.L.ahead t z 0 := by
  have mono := (σ.placed t).mono
  -- a cue of the barrier that the thread passes at a record is that record's
  have only {i r : Nat} {s : Line} (hi : i+1 ≤ (σ.tags t).length) (h1 : σ.spot t i ≤ r) (h2 : r < σ.spot t (i+1)) (hs : (σ.lines t)[r]? = some s) (hb : s.2.2.sync = .bar z) :
      r = σ.spot t i ∧ ∃ x, (σ.tags t)[i]? = some (some x) ∧ B.L.Special t i x (.bar z) := by
    obtain ⟨n,x,hn,tag,at_,fit,nx⟩ := (σ.placed t).full hs (fun l => by rw [Line.Loose,hb] at l; cases l.1) (h2.trans_le (mono hi))
    obtain rfl : n = i := by
      rcases Nat.lt_trichotomy n i with lt | e | lt
      · have := mono (show n+1 ≤ i from lt); omega
      · exact e
      · have := mono (show i+1 ≤ n from lt); omega
    exact ⟨at_.symm,x,tag,B.special ⟨hs,tag,at_,fit⟩ hb⟩
  intro i
  induction i with
  | zero =>
    intro _
    have : rounds (σ.lines t) z (σ.spot t 0) = 0 := by
      refine List.countP_eq_zero.mpr fun s hs hd => ?_
      obtain ⟨r,hr,e⟩ := List.mem_iff_getElem.mp hs
      rw [List.length_take] at hr
      rw [List.getElem_take] at e
      obtain ⟨n,x,hn,tag,at_,fit,nx⟩ := (σ.placed t).full (r := r) (List.getElem?_eq_some_iff.mpr ⟨by omega,e⟩) (fun l => by rw [Line.Loose,of_decide_eq_true hd] at l; cases l.1)
        ((show r < σ.spot t 0 by omega).trans_le (mono (Nat.zero_le _)))
      have := mono (Nat.zero_le n); omega
    rw [this,Nat.add_zero]
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    have st := rounds_step (S := σ.lines t) (z := z) (mono (show i ≤ i+1 from Nat.le_succ i)) fun r s h1 h2 hs hb => (only hi h1 h2 hs hb).1
    by_cases sp : ∃ x, (σ.tags t)[i]? = some (some x) ∧ B.L.Special t i x (.bar z)
    · obtain ⟨x,tag,sp⟩ := sp
      obtain ⟨s,A,hb,lt⟩ := B.cue tag sp nz
      rw [ite_eq_left ⟨lt,s,A.cue,hb⟩] at st
      have := sp.ahead
      omega
    · rw [ite_eq_right (fun ⟨lt,s,hs,hb⟩ => sp (only hi le_rfl lt hs hb).2)] at st
      have le : i+1 ≤ (B.halt t).pre.length := by rw [← B.size]; exact hi
      have down := B.L.ahead_le (z := z) (show i ≤ i+1 from Nat.le_succ i) le
      have top := B.L.ahead_le (z := z) (Nat.zero_le i) (Nat.le_of_succ_le le)
      by_contra ne
      obtain ⟨j,lt,x,hx,good,sj,e⟩ := B.L.round (z := z) (n := B.L.ahead t z (i+1)) le le_rfl (by omega)
      have s1 := sj.ahead
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lt | rfl
      · have := B.L.ahead_le (z := z) (show j+1 ≤ i from lt) (Nat.le_of_succ_le le); omega
      · exact sp ⟨x,by rw [← B.tags]; exact (hx.mark fun a ha p q y hy => σ.here hy).2.1,sj⟩

/-- A round has one cue in a script. -/
theorem _root_.Lachesis.GatedDelta.rounds_inj {S : List Line} {a b : Nat} {s s' : Line} (ha : S[a]? = some s) (hb : S[b]? = some s') (hs : s.2.2.sync = .bar z) (hs' : s'.2.2.sync = .bar z)
    (e : rounds S z a = rounds S z b) : a = b := by
  have go {a b : Nat} {s : Line} (ha : S[a]? = some s) (hs : s.2.2.sync = .bar z) (lt : a < b) : rounds S z a < rounds S z b := by
    have h1 : rounds S z (a+1) = rounds S z a + 1 := by simp [rounds,List.take_add_one,ha,hs]
    have h2 : rounds S z (a+1) ≤ rounds S z b := ((List.take_prefix_take_left (l := S) (show a+1 ≤ b from lt)).sublist).countP_le
    omega
  rcases Nat.lt_trichotomy a b with lt | h | lt
  · have := go ha hs lt; omega
  · exact h
  · have := go hb hs' lt; omega

include B in
/-- **What passes a round's cue follows each member's arrival** at its own cue of the round. -/
theorem meet (nz : z ≠ .start) {p : Nat} (hp : z.seat (wp t) = some p) (hr : (σ.lines t)[r]? = some s) (A' : σ.At t' r' i' s' x') (hc : t.1 = t'.1) (hs : s.2.2.sync = .bar z) (hs' : s'.2.2.sync = .bar z)
    (same : rounds (σ.lines t) z r = rounds (σ.lines t') z r') :
    ∃ i x a b, σ.At t r i s x ∧ H.X.ev a = .own t (t,i) 2 (Ledger.arrival z t.1 x) ∧ H.X.ev b = .own t' (t',i') 3 (passage z t.1 x') ∧ H.X.BasePath a b := by
  have fit := (due_tuned k).fit
  have full {t : Thread k} {i : Nat} (hi : i ≤ (σ.tags t).length) := B.count (t := t) (z := z) nz hi
  have T' : B.L.Turn z t'.1 (rounds (σ.lines t') z r') t' i' x' :=
    ⟨rfl,(B.at_ A'.tag).1,B.special A' hs',by rw [← A'.spot]; exact full (List.getElem?_eq_some_iff.mp A'.tag).1.le⟩
  obtain ⟨_,_,e'⟩ := T'.special.own
  obtain ⟨b,hb⟩ := σ.here (t := t') (i := i') (p := 3) (j := 0) (z := passage z t.1 x') (by rw [ownAt,σ.item A'.tag,e',hc]; rfl)
  have R := B.L.bar_rules fit (z := z) t.1
  have W : (B.L.plan z t.1).wait () (rounds (σ.lines t) z r + 1) b := ⟨t',i',x',⟨_,rfl,by rw [same,hc]; exact T'⟩,hb⟩
  obtain ⟨a,ha',-,heard⟩ := ((R.good H.ok b).wait W).reached _ (Nat.lt_succ_self _) (32*p + ln t) (Bar.seat_lt hp (Nat.mod_lt _ (by decide)))
  obtain ⟨v,i,x,T,⟨q,hq,e⟩,ha⟩ := ha'
  obtain rfl : v = t := by
    have l1 : ln v < 32 := Nat.mod_lt _ (by decide)
    have l2 : ln t < 32 := Nat.mod_lt _ (by decide)
    obtain rfl : q = p := by omega
    have := Bar.seat_inj hq hp
    exact Prod.ext (Fin.ext T.blk) (Fin.ext (by unfold wp at this; unfold ln at e; omega))
  have tag : (σ.tags v)[i]? = some (some x) := by rw [← B.tags]; exact (T.at_.mark fun _ _ _ _ _ hy => σ.here hy).2.1
  obtain ⟨s₁,A,h₁,-⟩ := B.cue tag T.special nz
  have at_ : σ.spot v i = r := rounds_inj A.cue hr h₁ hs (by
    have := full (List.getElem?_eq_some_iff.mp tag).1.le
    have := T.round; omega)
  rw [at_] at A
  obtain rfl := Option.some.inj (A.cue.symm.trans hr)
  refine ⟨i,x,a,b,A,ha,hb,?_⟩
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by obtain ⟨_, _, _, _, _, hcta, _⟩ := id H.graph; rw [hcta]; rfl
  have str : H.X.MorallyStrong a b := .of_acc ha hb (.inr ⟨.of_cta (by simp [Exec.ctaOf, Exec.thOf, ha, hb, cta, hc]) (by simp [Exec.strong, Exec.scope?, Exec.acc?, ha, Ledger.arrival, Op.scope?]),
    .of_cta (by simp [Exec.ctaOf, Exec.thOf, ha, hb, cta, hc]) (by simp [Exec.strong, Exec.scope?, Exec.acc?, hb, passage, Op.scope?])⟩)
  exact (heard str).2.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hb)

end Scene.Books
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.meet
