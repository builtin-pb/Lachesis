import Kernels.GatedDelta.HostFootprint
import Proofs.Kit.Value.Transfer
import Proofs.Kit.Value.Observe

/-! # The global writers

A send is the store from a half of a 64-row tile. A save is one b64 event
in a thread's state vector store. These witnesses can carry the issuer,
program point and turn facts from the walk. No disjointness, coverage of
individual bytes or coherence order is assumed.
-/

namespace Lachesis.GatedDelta
open Front

variable {E : Type}

structure Writes (k : KLaunch) (X : Exec (ids (Thread k) Nat Nat Loc) E) where
  send : Nat → Nat → Nat → Nat → E → E → E → Nat → Nat → Prop
  save : Nat → Nat → Nat → Nat → E → Nat → Prop
  sent : ∀ {b h t u w i r o c}, send b h t u w i r o c →
    b < B k ∧ h < 32 ∧ u < 2 ∧
    X.ev w = .unit i ⟨tileGlobal k 3 (start k (b+1)) h (start k b + 64*t) u, .copy r⟩ ∧
    ∃ v, X.ev r = .unit i ⟨tileShared c o (inside (start k (b+1)) (start k b + 64*t)), .read .weak (.feed .src) v⟩
  saved : ∀ {b h e q w v}, save b h e q w v →
    b < B k ∧ h < 32 ∧ e < 128 ∧ q < 64 ∧
    ∃ p m n, X.ev w = .own p (p,m) n (.acc ⟨gl k (stateAt k (writeSlot k b) h e (2*q)) 8, .write .weak v⟩)
  sends : ∀ b < B k, ∀ h < 32, ∀ t, 64*t < rows k b → ∀ u < 2, ∃ w i r o c, send b h t u w i r o c
  saves : ∀ b < B k, ∀ h < 32, ∀ e < 128, ∀ q < 64, ∃ w v, save b h e q w v
  all : ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global →
    (∃ b h t u i r o c, send b h t u w i r o c) ∨
    (∃ b h e q v, save b h e q w v) ∨
    (∃ c < k.nctas, ∃ j < 4, l ∈ gl k (work k c j) 128)

namespace Writes
variable {k : KLaunch} {d : KDecoded} {X : Exec (ids (Thread k) Nat Nat Loc) E}
  (W : Writes k X)

/-- What the TMA unit read from the output buffer, at each significance where it copies a real byte. -/
def SentValue (b h : Nat) (O : Mat) : Prop :=
  ∀ {t u w i r o c}, W.send b h t u w i r o c →
    ∀ a < 64, 64*t+a < rows k b → ∀ e < 64,
      O (64*t+a) (64*u+e) < 256^2 ∧ ∀ y < 2, ∀ z : Nat,
        (X.fp r)[z]? = some (sm c (o + spot a e y)) →
        (X.rv r).part 8 z = some (O (64*t+a) (64*u+e) / 256^y % 256)

/-- The two f32 words of each state store. -/
def SavedValue (b h : Nat) (S : Mat) : Prop :=
  ∀ {e q w v}, W.save b h e q w v → ∀ a < 2, v.field (4*a) 4 = S e (2*q+a)

variable {b h t u o c e q v : Nat} {w i r : E}

theorem send_event (hs : W.send b h t u w i r o c) :
    X.Writes w ∧ ¬X.IsInit w ∧
    X.fp w = tileGlobal k 3 (start k (b+1)) h (start k b + 64*t) u ∧
    X.fp r = tileShared c o (inside (start k (b+1)) (start k b + 64*t)) ∧ X.wv w = X.rv r := by
  obtain ⟨-, -, -, hw, _, hr⟩ := W.sent hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Exec.Writes, Exec.acc?, hw]; rfl
  · simp [Exec.IsInit, hw]
  · rw [Exec.fp, hw]
  · rw [Exec.fp, hr]
  · rw [Exec.wv, Exec.acc?, hw]

theorem save_event (hs : W.save b h e q w v) :
    X.Writes w ∧ ¬X.IsInit w ∧ X.fp w = gl k (stateAt k (writeSlot k b) h e (2*q)) 8 ∧ X.wv w = .num v := by
  obtain ⟨-, -, -, -, _, _, _, hw⟩ := W.saved hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Exec.Writes, Exec.acc?, hw]; rfl
  · simp [Exec.IsInit, hw]
  · rw [Exec.fp, hw]; rfl
  · rw [Exec.wv, Exec.acc?, hw]; rfl

include W in
theorem confined (s : Setup k d) : Confined k X := by
  intro w l hw hi hl hg
  rcases W.all _ _ hw hi hl hg with ⟨b,h,t,u,i,r,o,c,hs⟩ | ⟨b,h,e,q,v,hs⟩ | ⟨c,hc,j,hj,hs⟩
  · obtain ⟨hb,hh,hu,-⟩ := W.sent hs
    rw [Exec.In, (W.send_event hs).2.2.1] at hl
    exact .inl (s.tile_within (s.start_le hb) hh hu hl)
  · obtain ⟨hb,hh,he,hq,-⟩ := W.saved hs
    rw [Exec.In, (W.save_event hs).2.2.1] at hl
    obtain ⟨y, hy, hl⟩ := mem_gl hl
    obtain ⟨h1,h2⟩ := pair_bounds (k := k) (slot := writeSlot k b) hh he hq
    exact .inr (.inl ⟨b,hb,stateAt k (writeSlot k b) h e (2*q) + y - state k (writeSlot k b),
      by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩)
  · obtain ⟨y,hy,hl⟩ := mem_gl hs
    have := s.work_bounds hc hj
    exact .inr (.inr ⟨work k c j + y - Arr.work.addr k,by omega,by rwa [Nat.add_sub_of_le (by omega)]⟩)

end Writes
end Lachesis.GatedDelta
