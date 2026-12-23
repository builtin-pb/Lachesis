import Proofs.FA4.Protocol.Inverse

/-!
# How much of each stream is available

Place each phase between the last possible deposit and its earliest
consumer. The two checks are unary. The producer check uses only the
index of the work being sent. The consumer check uses only its own
position, even when the preceding deposit was on another tile.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Exec.Protocol

def Slot.Valid : Slot → Prop
  | .elect warp _ => warp < 16
  | .lane t _ => t < 512

def arriveStage : Site → Nat
  | .bar .. => 2
  | _ => 0

def waitStage : Site → Nat
  | .bar .. => 3
  | _ => 1

namespace Supply

variable {n k t i j m b h pc a : Nat} {wins : Bool} {p : Point} {s : Site} {w : Word}

-- The key following a tile boundary comes after one extra round for the tail.
def frame (k m : Nat) := m + m/k
def atRound (v e : Nat) := 3 + 10*v + e

-- All slots of the addressed phase must exist, including those of the
-- high half of a sum. A partial phase after the drain need never be full.
def due (n k : Nat) : Word → Nat → Nat → Prop
  | .bar x, m, t =>
    if x = 0 then m = 0 ∧ 0 < t
    else if x = 2 then (m = 0 ∧ 1 < t) ∨ (m = 1 ∧ atRound (n*(k+1)) 5 < t)
    else 3 ≤ x ∧ x < 11 ∧ m < n*(k+1) ∧ atRound m (if x < 7 then 3 else 6) < t
  | .mb b, m, t =>
    b % 8 = 0 ∧
    if 32 ≤ b ∧ b < 80 then
      let r := 3*m+(b-32)/8%3
      r < 2*(n*k) ∧
        atRound (frame k (r/2) + if b < 56 then 0 else r%2) (if b < 56 then 0 else 1) < t
    else if 80 ≤ b ∧ b < 128 then
      m < n*k ∧ atRound (frame k m) (if b < 96 then 1 else 7) < t
    else if b = 192 ∨ b = 200 then
      m < n*(k+1) ∧ (if b = 192 then atRound m 7 else atRound (m+1) 4) < t
    else (b < 32 ∨ b = 144 ∨ b = 152 ∨ 208 ≤ b ∧ b < 240) ∧ m < n ∧
      atRound (m*(k+1)) (if b < 16 then 0 else 10*k + if b < 208 then 1 else if b < 224 then 7 else 9) < t

/-! ## Deposits -/

private def Verify (n k : Nat) (w : Word) (m j a : Nat) (x : Slot) : Prop :=
  x.Valid ∧ ∀ u win p, x.Fits u win p →
    ∃ s, siteAt n k u win p = some s ∧ s.sends = some (w,m,j) ∧ epoch n k (u/32) p (arriveStage s) < a

private def Pay (n k : Nat) (w : Word) (m j a : Nat) : Prop :=
  Verify n k w m j a (slot n k w m j)

private theorem decompose (hk : 0 < k) (h : m < n*k) :
    ∃ i j, i < n ∧ j < k ∧ m = i*k+j := by
  exact ⟨m/k,m%k,(Nat.div_lt_iff_lt_mul hk).mpr h,Nat.mod_lt m hk,by rw [Nat.mul_comm,Nat.div_add_mod]⟩

private theorem frame_key (i : Nat) (hl : h < k) : frame k (i*k+h) = i*(k+1)+h := by
  rw [frame, quotient i hl, Nat.mul_succ]
  omega

private theorem frame_next {k m : Nat} : frame k m < frame k (m+1) := by
  have : m/k ≤ (m+1)/k := Nat.div_le_div_right (Nat.le_succ m)
  unfold frame
  omega

/-- After choosing a tile and round, specialize the slot once and read its
site. In particular a lane does not need to have won any election. -/
local macro "checkSeat" : tactic => `(tactic| (
    simp only [Verify,Slot.Valid,Slot.Fits]
    constructor
    · omega
    rintro u win p h
    first | (obtain ⟨hu,hwin,hp⟩ := h; subst win p) | (obtain ⟨hu,hp⟩ := h; subst u p)
    (try split_ifs) <;> simp (disch := omega) only [siteAt,Site.tile,Site.stage,
      ite_true,ite_false,ite_eq_left,ite_eq_right]
    all_goals
      simp [Site.loader,Site.mma,Site.correction,Site.softmax,Site.epilogue,
        Site.entry,Site.drain,Site.sends,arriveStage]
      simp (disch := omega) [epoch,splitAt,tileTime,passed,ite_eq_left,ite_eq_right]
      try omega))

set_option maxHeartbeats 3500000

private theorem named (hk : 0 < k) (ht : due n k (.bar b) m a) (hj : j < (Word.bar b).mode.slots) :
    Pay n k (.bar b) m j a := by
  by_cases zero : b = 0
  · subst b
    simp [due] at ht
    simp [Word.mode,Mode.slots] at hj
    obtain ⟨rfl,ha⟩ := ht
    simp [Pay,slot,namedSlot,entryPt]
    checkSeat
    split_ifs <;> omega
  by_cases two : b = 2
  · subst b
    simp [due,atRound] at ht
    simp [Word.mode,Mode.slots] at hj
    rcases ht with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [Pay,slot,namedSlot] <;> checkSeat
  simp [due,atRound,zero,two] at ht
  simp [Word.mode,zero,two,Mode.slots] at hj
  obtain ⟨i,l,hi,hl,rfl⟩ := decompose (show 0 < k+1 by omega) ht.2.2.1
  simp [Pay,slot,namedSlot,zero,two,quotient i hl,remainder i hl]
  split <;> checkSeat
  all_goals split_ifs at ht ⊢ <;> omega

private theorem perTile
    (hb : b = 0 ∨ b = 8 ∨ b = 16 ∨ b = 24 ∨ b = 144 ∨ b = 152 ∨
      b = 208 ∨ b = 216 ∨ b = 224 ∨ b = 232)
    (hk : 0 < k) (ht : due n k (.mb b) m a) (hj : j < (Word.mb b).mode.slots) :
    Pay n k (.mb b) m j a := by
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [due,atRound] at ht
    simp [Word.mode,Word.count,Mode.slots] at hj
    simp (disch := omega) [Pay,slot,ite_eq_right]
    checkSeat

private theorem score
    (hb : b = 80 ∨ b = 88 ∨ b = 96 ∨ b = 104 ∨ b = 112 ∨ b = 120)
    (hk : 0 < k) (ht : due n k (.mb b) m a) (hj : j < (Word.mb b).mode.slots) :
    Pay n k (.mb b) m j a := by
  have hm : m < n*k := by
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [due] at ht <;> exact ht.1
  by_cases high : (b = 96 ∨ b = 104) ∧ 128 ≤ j
  · obtain ⟨hb,hj'⟩ := high
    rcases m with _|m
    · rcases hb with rfl|rfl
      all_goals
        simp [due,frame,atRound] at ht
        simp [Word.mode,Word.count,Mode.slots] at hj
        simp (disch := omega) [Pay,slot,sumSlot,ite_eq_right]
        checkSeat
    obtain ⟨i,l,hi,hl,rfl⟩ := decompose hk (show m < n*k by omega)
    have hf := frame_next (k := k) (m := i*k+l)
    rw [frame_key i hl] at hf
    rcases hb with rfl | rfl
    all_goals
      simp [Word.mode,Word.count,Mode.slots] at hj
      simp [due,atRound] at ht
      simp (disch := omega) [Pay,slot,sumSlot,quotient i hl,remainder i hl,ite_eq_right]
      checkSeat
  obtain ⟨i,l,hi,hl,rfl⟩ := decompose hk hm
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [Word.mode,Word.count,Mode.slots] at hj
    simp [due,atRound,frame_key i hl] at ht
    simp at high
    simp (disch := omega) [Pay,slot,sumSlot,quotient i hl,remainder i hl,ite_eq_left]
    checkSeat

private theorem perRound (hb : b = 192 ∨ b = 200)
    (hk : 0 < k) (ht : due n k (.mb b) m a) (hj : j < (Word.mb b).mode.slots) :
    Pay n k (.mb b) m j a := by
  have hm : m < n*(k+1) := by rcases hb with rfl|rfl <;> simp [due] at ht <;> exact ht.1
  obtain ⟨i,l,hi,hl,rfl⟩ := decompose (Nat.succ_pos k) hm
  rcases hb with rfl|rfl
  all_goals
    simp [Word.mode,Word.count,Mode.slots] at hj
    simp [due,atRound] at ht
    simp [Pay,slot,corrSlot,quotient i hl,remainder i hl]
    checkSeat

private theorem ring {r : Nat} (h : b = 32 ∨ b = 56) (hk : 0 < k) (hr : r < 2*(n*k))
    (he : atRound (frame k (r/2) + if b = 32 then 0 else r%2) (if b = 32 then 0 else 1) < a)
    (hj : j < (Word.mb (Site.ring b r)).mode.slots) :
    Pay n k (.mb (Site.ring b r)) (r/3) j a := by
  obtain ⟨i,l,hi,hl,hq⟩ := decompose hk (show r/2 < n*k by omega)
  have h0 : (r/2)/k = i := by rw [hq,quotient i hl]
  have h1 : (r/2)%k = l := by rw [hq,remainder i hl]
  rcases h with rfl|rfl
  · have : j < 3 := by
      simpa (disch := omega) [Site.ring,Word.mode,Mode.slots,ite_eq_left,ite_eq_right] using hj
    simp [atRound,hq,frame_key i hl] at he
    simp only [Pay,copy_slot,copySlot,h0,h1]
    checkSeat
    all_goals unfold Site.ring; omega
  · have : j = 0 := by
      have hi : Site.ring 56 r < 96 := by unfold Site.ring; omega
      have lo : ¬ (Site.ring 56 r < 16 ∨ 32 ≤ Site.ring 56 r ∧ Site.ring 56 r < 56) :=
        by unfold Site.ring; omega
      simpa [Word.mode,lo,Mode.slots,Word.count,hi,Nat.lt_one_iff] using hj
    subst j
    simp [atRound,hq,frame_key i hl] at he
    simp only [Pay,release_slot,releaseSlot,h0,h1]
    split <;> checkSeat
    all_goals unfold Site.ring; omega

private theorem paid (hk : 0 < k) (ht : due n k w m a) (hj : j < w.mode.slots) : Pay n k w m j a := by
  cases w with
  | bar b => exact named hk ht hj
  | mb b =>
    have orig := ht
    rw [due] at ht
    obtain ⟨align,ht⟩ := ht
    split at ht
    · rename_i rc
      let r := 3*m+(b-32)/8%3
      have hr : r/3 = m := by unfold r; omega
      obtain ⟨size,when⟩ := ht
      by_cases h : b < 56
      · have e : Site.ring 32 r = b := by unfold Site.ring r; omega
        rw [← e] at hj; rw [← hr,← e]
        apply ring (.inl rfl) hk size _ hj
        simpa [h] using when
      have e : Site.ring 56 r = b := by unfold Site.ring r; omega
      rw [← e] at hj; rw [← hr,← e]
      apply ring (.inr rfl) hk size _ hj
      simpa [h] using when
    · split at ht
      · exact score (by omega) hk orig hj
      split at ht
      · exact perRound (by omega) hk orig hj
      exact perTile (by omega) hk orig hj

/-! ## Requests -/

private theorem bounds (hi : i < n) :
    i*k + k ≤ n*k ∧ i*(k+1) + (k+1) ≤ n*(k+1) := by
  simp only [← Nat.succ_mul]
  exact ⟨Nat.mul_le_mul_right _ hi,Nat.mul_le_mul_right _ hi⟩

private theorem upper (hk : 0 < k) (h : m < i*k+k) : frame k m ≤ m+i := by
  have : m/k < i+1 := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.succ_mul]; exact h)
  unfold frame
  omega

private theorem refill {r : Nat} (hk : 0 < k) (hj : j ≤ k) (hi : i*k+j ≤ n*k)
    (hb : b = 32 ∨ b = 56) (hr : r ≤ 2*(i*k+j)+2) (he : r/3 = m+1)
    (ha : atRound (i*(k+1)+j) (if r/2 ≤ i*k+j then 0 else 2) ≤ a) :
    due n k (.mb (Site.ring b r)) m a := by
  have := upper (m := (r-3)/2) (i := i) hk (by omega)
  unfold atRound at ha
  rw [Nat.mul_succ] at ha
  have eq : 3*m+(Site.ring b r-32)/8%3 = r-3 := by unfold Site.ring; omega
  have lo : 32 ≤ Site.ring b r ∧ Site.ring b r < 80 := by unfold Site.ring; omega
  rw [due,ite_eq_left lo]
  refine ⟨by unfold Site.ring; omega,?_⟩
  simp only [eq,atRound]
  split_ifs at ha ⊢ <;> omega

private theorem consume {r : Nat} (hk : 0 < k) (hi : i < n) (hr : r/2 ≤ i*k+j)
    (he : r/3+1 = m+1) (hj : r/2 < i*k+k) (ha : atRound (i*(k+1)+j) 1 ≤ a) :
    due n k (.mb (Site.ring 32 r)) m a := by
  have := upper (i := i) hk hj
  have limit := (bounds (k := k) hi).1
  unfold atRound at ha
  rw [Nat.mul_succ] at ha
  have eq : 3*m+(Site.ring 32 r-32)/8%3 = r := by unfold Site.ring; omega
  have lo : 32 ≤ Site.ring 32 r ∧ Site.ring 32 r < 80 := by unfold Site.ring; omega
  have copy : Site.ring 32 r < 56 := by unfold Site.ring; omega
  rw [due,ite_eq_left lo]
  refine ⟨by unfold Site.ring; omega,?_⟩
  simp only [eq,atRound,copy,ite_true]
  omega

open Site

-- Compute just the requests. No sender, sender PC or seat enters the calculation.
local macro "asks " f:ident " at " l:ident ", " hs:ident ", " w:ident : tactic =>
  `(tactic| (
    simp only [$f:ident] at $l:ident
    split at $l:ident <;> first | (split at $l:ident <;> cases $l:ident) | cases $l:ident
    all_goals simp only [Site.returns,Option.some.injEq,Prod.mk.injEq] at $hs:ident
    all_goals first | contradiction | (obtain ⟨ew,claim⟩ := $hs:ident; subst $w:ident)))

local macro "date" : tactic => `(tactic|
  simp (disch := omega) [epoch,tileTime,splitAt,passed,min_def,ite_eq_left,ite_eq_right])

private theorem first (ht : t < 512) (hl : entry t wins pc = some s)
    (hs : s.returns = some (w,m+1)) :
    due n k w m (epoch n k (t/32) ⟨0,0,pc⟩ (waitStage s)) := by
  asks entry at hl, hs, w
  all_goals
    simp [due,epoch,waitStage,splitAt,passed]
    (try split_ifs) <;> omega

private theorem last (hk : 0 < k) (hl : drain n k t wins pc = some s)
    (hs : s.returns = some (w,m+1)) :
    due n k w m (epoch n k (t/32) ⟨n+1,0,pc⟩ (waitStage s)) := by
  asks drain at hl, hs, w
  all_goals
    simp only [waitStage]
    date
    first
    | refine refill (i := n) (j := 0) hk (by omega) (by omega) (.inr rfl) ?_ ?_ ?_
    | have : n = m+1 := by omega
      subst n
      simp [due,atRound,Nat.succ_mul]
      omega
    | simp [due,atRound]; (try split_ifs) <;> omega
    all_goals first | omega | (unfold atRound; split_ifs <;> omega)

private theorem load (hk : 0 < k) (hi : i < n) (ht : t/32 = 14)
    (hj : stage k j pc 428 509) (hl : loader k i j wins pc = some s)
    (hs : s.returns = some (w,m+1)) :
    due n k w m (epoch n k (t/32) ⟨i+1,j,pc⟩ (waitStage s)) := by
  have lim := bounds (k := k) hi
  asks loader at hl, hs, w
  all_goals
    simp [stage] at hj
    simp only [waitStage,ht]
    date
    first
    | apply refill (i := i) (j := j) hk (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold atRound; split_ifs <;> omega
    | have : i = m+1 := by omega
      subst i
      simp [due,atRound,Nat.succ_mul]
      omega

private theorem matrix (hk : 0 < k) (hi : i < n) (ht : t/32 = 12)
    (hj : stage k j pc 753 989) (hl : mma k i j wins pc = some s)
    (hs : s.returns = some (w,m+1)) :
    due n k w m (epoch n k (t/32) ⟨i+1,j,pc⟩ (waitStage s)) := by
  have lim := bounds (k := k) hi
  asks mma at hl, hs, w
  all_goals
    simp [stage] at hj
    simp only [waitStage,ht]
    date
    first
    | apply consume (i := i) (j := j) hk hi (by omega) (by omega) (by omega)
      unfold atRound; omega
    | have hf := upper (i := i) (m := m) hk (by omega)
      simp [due,atRound,Nat.mul_succ]
      omega
    | have : i = m := by omega
      subst m
      simp [due,atRound]
      omega

private theorem soft (hk : 0 < k) (hi : i < n) (ht : t < 256)
    (hj : stage k j pc 2531 3449) (hl : softmax k i j t wins pc = some s)
    (hs : s.returns = some (w,m+1)) :
    due n k w m (epoch n k (t/32) ⟨i+1,j,pc⟩ (waitStage s)) := by
  have lim := bounds (k := k) hi
  asks softmax at hl, hs, w
  all_goals
    simp [stage] at hj
    have groups : t/128 = 0 ∨ t/128 = 1 := by omega
    rcases groups with g | g <;> simp only [waitStage,g] <;> date
    all_goals
      first
      | have hf := upper (i := i) (m := m) hk (by omega)
        simp [due,atRound,Nat.mul_succ]
        omega
      | simp [due,atRound]
        omega

private theorem corr (hk : 0 < k) (hi : i < n) (ht : t/128 = 2)
    (hj : stage k j pc 3562 4019) (hl : correction k i j t pc = some s)
    (hs : s.returns = some (w,m+1)) :
    due n k w m (epoch n k (t/32) ⟨i+1,j,pc⟩ (waitStage s)) := by
  have lim := bounds (k := k) hi
  asks correction at hl, hs, w
  all_goals
    simp [stage] at hj
    simp only [waitStage]
    date
    first
    | have : i = m+1 := by omega
      subst i
      simp [due,atRound,Nat.succ_mul]
      omega
    | have : i = m := by omega
      subst m
      simp [due,atRound]
      omega
    | simp [due,atRound]; split_ifs <;> omega

private theorem epi (hi : i < n) (ht : t/32 = 13) (hl : epilogue i t pc = some s)
    (hs : s.returns = some (w,m+1)) :
    due n k w m (epoch n k (t/32) ⟨i+1,0,pc⟩ (waitStage s)) := by
  asks epilogue at hl, hs, w
  all_goals
    simp only [waitStage,ht]
    date
    have : i = m := by omega
    subst m
    simp [due,atRound]
    omega

private theorem requested (hk : 0 < k) (ht : t < 512) (hl : siteAt n k t wins p = some s)
    (hs : s.returns = some (w,m+1)) : due n k w m (epoch n k (t/32) p (waitStage s)) := by
  obtain ⟨_|i,j,pc⟩ := p
  · simp [siteAt] at hl
    obtain ⟨rfl,hl⟩ := hl
    exact first ht hl hs
  simp only [siteAt,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] at hl
  split at hl
  · simp only [Site.tile] at hl
    split_ifs at hl <;> first
      | exact soft hk (by omega) (by omega) (by assumption) hl hs
      | exact corr hk (by omega) (by omega) (by assumption) hl hs
      | exact matrix hk (by omega) (by omega) (by assumption) hl hs
      | exact load hk (by omega) (by omega) (by assumption) hl hs
      | subst j; exact epi (by omega) (by omega) hl hs
  split at hl <;> try contradiction
  rename_i h
  obtain ⟨e,rfl⟩ := h
  cases e
  exact last hk hl hs

end Supply

/-- Each requested seat has a contributor before the return. The
contributor can be a fixed thread or the elected lane of a warp. -/
theorem supplies {n k t m j : Nat} {wins : Bool} {p : Point} {s : Site} {w : Word}
    (hk : 0 < k) (ht : t < 512) (hl : siteAt n k t wins p = some s)
    (hs : s.returns = some (w,m+1)) (hj : j < w.mode.slots) :
    ∃ x : Slot, x.Valid ∧ ∀ u win p', x.Fits u win p' →
      ∃ s', siteAt n k u win p' = some s' ∧ s'.sends = some (w,m,j) ∧
        Earlier n k (u/32) p' (arriveStage s') (t/32) p (waitStage s) := by
  obtain ⟨ok,h⟩ := Supply.paid hk (Supply.requested hk ht hl hs) hj
  refine ⟨_,ok,fun u win p' hp => ?_⟩
  obtain ⟨v,hv,he,earlier⟩ := h u win p' hp
  exact ⟨v,hv,he,.inl earlier⟩

#print axioms supplies

end Lachesis.FA4.Protocol
