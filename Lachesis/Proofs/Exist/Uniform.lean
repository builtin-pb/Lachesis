import Proofs.Exist.Meetings
import Proofs.Exist.LaneAlloc

/-!
# Warp geometry and argument agreement

A list of threads at one slot maps injectively into the lanes the
launch holds. At full size this gives a permutation of the lane range,
including when the last warp has fewer than 32 participants.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P} {t u : Th} {us : List Th}

theorem bits_same (fit : Basis P) (h : Warp P t u) (q : Fin 32) :
    (P.env t).lanes.testBit q.val = (P.env u).lanes.testBit q.val := by
  apply Bool.eq_iff_iff.mpr
  rw [fit.lanes,fit.lanes]
  exact exists_congr fun v => and_congr
    ⟨fun hv => ⟨h.1.symm.trans hv.1,h.2.symm.trans hv.2⟩,fun hv => ⟨h.1.trans hv.1,h.2.trans hv.2⟩⟩ Iff.rfl

theorem peers_same (h : a.slot t = a.slot u) : (P.env t).peers (a.mask t) = (P.env u).peers (a.mask u) := by
  unfold Env.peers Env.mates
  simp only [bits_same a.fit (a.warp h),(a.slot_iff.mp h).1]

/-- Threads at one slot which its membermask names are fewer than its participants, or all of them.
Under the full membermask one of these leads, and their weights are a whole warp's. -/
theorem warp_lanes (nd : us.Nodup) (slot : ∀ u ∈ us, a.slot u = a.slot t) (named : ∀ u ∈ us, a.Named u) :
    us.length < (P.env t).peers (a.mask t) ∨
    ((∀ u, Warp P u t → (a.mask t).testBit (P.env u).lane → u ∈ us) ∧
      (P.env t).peers (a.mask t) = us.length ∧
      (a.mask t = full → (∃ v ∈ us, ∀ u ∈ us, (P.env u).leads = true ↔ u = v) ∧
        (us.map fun u => weight (P.env u)).sum = 32)) := by
  let lanes := (List.finRange 32).filter fun q => (P.env t).lanes.testBit q.val && (a.mask t).testBit q.val
  let lane (u : Th) := (P.env u).lane
  have bound (u : Th) (hu : Warp P u t) (hn : (a.mask t).testBit (lane u)) : lane u ∈ lanes :=
    List.mem_filter.mpr ⟨List.mem_finRange _,by
      rw [(a.fit.lanes t (lane u)).mpr ⟨u,⟨hu.1.symm,hu.2.symm⟩,rfl⟩,hn]; rfl⟩
  have here (u) (hu : u ∈ us) : lane u ∈ lanes :=
    bound u (a.warp (slot _ hu)) ((a.slot_iff.mp (slot _ hu)).1 ▸ named _ hu)
  have inj (u v : Th) (hu : Warp P u t) (hv : Warp P v t) (he : lane u = lane v) : u = v :=
    a.fit.places u v (hu.1.trans hv.1.symm) (by
      have h := congrArg Fin.val he
      have := hu.2.trans hv.2.symm
      simp only [lane,Env.lane] at h
      omega)
  have hn : (us.map lane).Nodup :=
    nd.map_on (fun u hu v hv => inj u v (a.warp (slot _ hu)) (a.warp (slot _ hv)))
  have hs : us.map lane ⊆ lanes := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact here u hu
  rcases lt_or_ge us.length lanes.length with h|h
  · exact .inl h
  have all : lanes ⊆ us.map lane := by
    intro i hi
    by_contra hm
    have hn' : (i :: us.map lane).Nodup := List.nodup_cons.mpr ⟨hm,hn⟩
    have hle := hn'.length_le_of_subset (List.cons_subset.mpr ⟨hi,hs⟩)
    simp only [List.length_cons,List.length_map] at hle
    omega
  have len : lanes.length = us.length := le_antisymm h (by
    simpa only [List.length_map] using hn.length_le_of_subset hs)
  have limit : lanes.length ≤ 32 := by
    simpa only [List.length_finRange] using
      (List.length_filter_le (fun q => (P.env t).lanes.testBit q.val && (a.mask t).testBit q.val) (List.finRange 32))
  refine .inr ⟨fun u hu hn => ?_,len,fun whole => ?_⟩
  · obtain ⟨v,hv,he⟩ := List.mem_map.mp (all (bound u hu hn))
    exact inj _ _ (a.warp (slot _ hv)) hu he ▸ hv
  have live := bound t ⟨rfl,rfl⟩ (whole ▸ full_names _)
  obtain ⟨q,hq,hfirst⟩ : ∃ q ∈ lanes, lanes.head? = some q := by
    cases eq : lanes with
    | nil => rw [eq] at live; cases live
    | cons => exact ⟨_,List.mem_cons_self,rfl⟩
  obtain ⟨v,hv,he⟩ := List.mem_map.mp (all hq)
  have lead (u) (hu : u ∈ us) : (P.env u).leads = true ↔ u = v := by
    rw [Env.leads,funext (bits_same a.fit (a.warp (slot _ hu))),← List.head?_filter,decide_eq_true_eq]
    have : (List.finRange 32).filter (fun k => (P.env t).lanes.testBit k.val) = lanes :=
      List.filter_congr fun q _ => by rw [whole,full_names,Bool.and_true]
    rw [this]
    change lanes.head? = some (lane u) ↔ _
    rw [hfirst,← he,Option.some.injEq]
    exact ⟨fun eq => inj u v (a.warp (slot _ hu)) (a.warp (slot _ hv)) eq.symm,fun eq => eq ▸ rfl⟩
  refine ⟨⟨v,hv,lead⟩,?_⟩
  · have hp := List.perm_cons_erase hv
    have neq := (List.nodup_cons.mp (hp.nodup_iff.mp nd)).1
    have rest : (us.erase v).map (fun u => weight (P.env u)) =
        (us.erase v).map (fun _ => 1) := by
      apply List.map_congr_left
      intro u hu
      have hne : u ≠ v := by rintro rfl; contradiction
      simp [weight,lead u (List.mem_of_mem_erase hu),hne]
    have hv' : (P.env v).peers full = lanes.length := by
      have := peers_same (slot _ hv)
      rw [(a.slot_iff.mp (slot _ hv)).1,whole] at this
      rw [this,← whole]; rfl
    rw [(hp.map _).sum_eq,List.map_cons,List.sum_cons,rest,List.map_const',List.sum_replicate_nat,
      weight,ite_eq_left ((lead v hv).mpr rfl),hv']
    have := hp.length_eq
    rw [List.length_cons] at this
    omega

/-! ## Agreement within a meeting

A passing instance check puts the lanes on the same line. The
argument check covers the CTA barrier identifier and allocation size,
while Counts covers the count operand. Shared matrix addresses are
checked in the same CTA. -/

namespace Lane

variable {i j : Instr R} {x y : Nat} {ins : Offers}

structure Present (a : Cut P) (t : Th) (i : Instr R) (x : Nat) : Prop where
  active : ∃ g, (P.env t).code[(a.s t).pc]? = some (g,i) ∧
    g.eval (P.env t) (a.s t) = some true
  mask : i.mask ≠ none
  named : a.Named t
  legal : legal (P.env t) (a.s t) x i

/-- Only a line that meets the whole warp has a duty after its meeting, or counts in its cluster's rounds. -/
theorem Present.whole (h : Present a t i x) (busy : duty (P.env t) (a.s t) x i ≠ .immediate ∨ tick i ≠ 0) :
    a.mask t = full := by
  obtain ⟨g,line,_⟩ := h.active
  have : i.mask = some (.imm full) := by cases i <;> simp [duty,tick] at busy <;> rfl
  exact (lineMask_eq line).trans (maskAt_full this)

def Good (a : Cut P) (t : Th) (i : Instr R) (x : Nat) (ins : Offers) : Prop :=
  (MeetOk (a.s t) ins && check (P.env t) x ins i) = true

private theorem offered {q o} {p : Offer → Bool} (h : ins.all p) (he : ins q = some o) : p o := by
  have h := List.all_eq_true.mp h q (List.mem_finRange q)
  rw [he] at h
  exact h

theorem uniform (hc : Counts P) (slot : a.slot t = a.slot u)
    (ht : Present a t i x) (hu : Present a u j y)
    (ot : ins (P.env t).lane = some ⟨(a.s t).pc,x⟩)
    (ou : ins (P.env u).lane = some ⟨(a.s u).pc,y⟩)
    (yes : Good a t i x ins) :
    Good a u j y ins ∧ tick i = tick j ∧
      duty (P.env t) (a.s t) x i = duty (P.env u) (a.s u) y j := by
  simp only [Good,Bool.and_eq_true] at yes
  obtain ⟨site,chk⟩ := yes
  have pc : (a.s t).pc = (a.s u).pc := by
    exact (beq_iff_eq.mp (offered (p := fun o => o.site == (a.s t).pc) site ou)).symm
  have arg (h : ArgOk x ins) : x = y := by
    have left := offered (p := fun o => o.arg == x) h ot
    have right := offered (p := fun o => o.arg == x) h ou
    exact (beq_iff_eq.mp left).trans (beq_iff_eq.mp right).symm
  have warp := a.warp slot
  have meets := (a.sync slot).1
  obtain ⟨code,matrix,_⟩ := a.fit.shared _ _ warp
  obtain ⟨g,line,hgt⟩ := ht.active
  obtain ⟨f,line',hgu⟩ := hu.active
  rw [← pc,← code,line] at line'
  cases line'
  have site' : MeetOk (a.s u) ins := by
    unfold MeetOk at site ⊢
    rw [← pc]
    exact site
  unfold Good
  rw [site',Bool.true_and]
  refine ⟨?_,rfl,?_⟩
  · cases i <;> first
    | rfl
    | rw [← arg chk]; exact chk
    | rw [check,← matrix]; exact chk
  · have tl := ht.legal
    have ul := hu.legal
    cases i <;> try rfl
    case bar b n w =>
      obtain ⟨v,hv,_⟩ := tl
      obtain ⟨v',hv',_⟩ := ul
      have eq := hc t u _ _ _ _ _ warp line _ _ _ _ meets
        rfl pc (a.run t) (a.run u) hgt hgu v v' hv hv'
      rw [duty,duty,hv,hv',Option.getD_some,Option.getD_some,eq,arg chk]
    case alloc => rw [arg chk]; rfl

theorem Present.bar {b k wait} (ht : Present a t i x)
    (h : duty (P.env t) (a.s t) x i = .cta b k wait) :
    k % 32 = 0 ∧ (k = 0 → wait = true) := by
  have hl := ht.legal
  unfold duty at h
  split at h <;> try contradiction
  obtain ⟨v,hv,ok⟩ := hl
  rw [hv,Option.getD_some] at h
  cases h
  unfold Env.barCount at ok
  split at ok
  · rename_i he
    rw [he]
    split at ok <;> simp_all
  · rename_i hn
    split at ok
    · exact ⟨by assumption,fun h => (hn h).elim⟩
    · cases ok

end Lane

end Lachesis.Exist
