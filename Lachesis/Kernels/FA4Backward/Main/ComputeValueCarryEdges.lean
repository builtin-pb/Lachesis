import Kernels.FA4Backward.Main.ComputeValueCarryStep

/-! # Carries in the five product streams

The rank is arbitrary: both issue events are in the same thread,
irrespective of which CTA owns their destination tensor cells. -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup Product
open Product.Issued (Consecutive Linked)

set_option maxHeartbeats 1600000
set_option maxRecDepth 32768

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : Nat → Nat} {j m : Nat}

theorem score_pipe (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (order : Foreign D H t pos) (hj : j < 2) (hm : m < work D t) :
    Consecutive (fun _ hi => h.score all hj hm hi) := by
  intro i hi
  exact h.score_step all order hj hm (i:=i) (k:=i+1) (by omega) (by omega) (score_next hm hi)

theorem gv_pipe (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (order : Foreign D H t pos) (hj : j < 2) (hm : m < work D t) :
    Consecutive (fun _ hi => h.gv all hj hm hi) := by
  intro i hi
  exact h.gv_step all order hj hm (i:=i) (k:=i+1) (by omega) (by omega) (gv_next hm hi)

theorem query_pipe (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (order : Foreign D H t pos) (hj : j < 2) (hm : m < work D t) :
    Linked (n:=2) (fun _ hs _ hi => h.query all hj hm hs hi) := by
  constructor
  · intro s hs i hi
    exact h.query_step all order hj hm (i:=i) (k:=i+1) hs hs (by omega) (by omega) (dq_next hm hs hi)
  intro s hs
  exact h.query_step all order hj hm (s:=s) (i:=7) (k:=0) (by omega) hs (by decide)
    (by decide) (dq_more hm hs)

private theorem key_pipe (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (order : Foreign D H t pos) (hj : j < 2) :
    Linked (n:=work D t) (fun _ hs _ hi => h.key all hj hs hi) := by
  constructor
  · intro s hs i hi
    have a : i < 8 := by omega
    have b : i+1 < 8 := by omega
    exact h.feeds all order hj (dk_at h.elect hs a) (dk_at h.elect hs b)
      (ready_kv h.active h.even (.inr rfl) (.inr rfl) a _)
      (ready_kv h.active h.even (.inr rfl) (.inr rfl) b _)
      (clean_kv b) rfl rfl (dk_next hs hi)
  intro s hs
  have a : s < work D t := by omega
  have b : 7 < 8 := by decide
  have c : 0 < 8 := by decide
  exact h.feeds all order hj (dk_at h.elect a b) (dk_at h.elect hs c)
    (ready_kv h.active h.even (.inr rfl) (.inr rfl) b _)
    (ready_kv h.active h.even (.inr rfl) (.inr rfl) c _)
    (clean_kv c) rfl rfl (dk_more hs)

private theorem value_pipe (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (order : Foreign D H t pos) (hj : j < 2) :
    Linked (n:=work D t) (fun _ hs _ hi => h.value all hj hs hi) := by
  constructor
  · intro s hs i hi
    have a : i < 8 := by omega
    have b : i+1 < 8 := by omega
    exact h.feeds all order hj (dv_at h.elect hs a) (dv_at h.elect hs b)
      (ready_kv h.active h.even (.inl rfl) (.inl rfl) a _)
      (ready_kv h.active h.even (.inl rfl) (.inl rfl) b _)
      (clean_kv b) rfl rfl (dv_next hs hi)
  intro s hs
  have a : s < work D t := by omega
  have b : 7 < 8 := by decide
  have c : 0 < 8 := by decide
  exact h.feeds all order hj (dv_at h.elect a b) (dv_at h.elect hs c)
    (ready_kv h.active h.even (.inl rfl) (.inl rfl) b _)
    (ready_kv h.active h.even (.inl rfl) (.inl rfl) c _)
    (clean_kv c) rfl rfl (dv_more hs)

theorem kv_pipe (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (order : Foreign D H t pos) (hj : j < 2) (x : Grad) :
    Linked (n:=work D t) (fun _ hs _ hi => h.kv all x hj hs hi) := by
  by_cases v : x = .v
  · simp only [kv,ite_eq_left v]
    exact h.value_pipe all order hj
  simp only [kv,ite_eq_right v]
  exact h.key_pipe all order hj

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.score_pipe
#print axioms Lachesis.Backward.Main.Issuer.Elected.gv_pipe
#print axioms Lachesis.Backward.Main.Issuer.Elected.kv_pipe
#print axioms Lachesis.Backward.Main.Issuer.Elected.query_pipe
