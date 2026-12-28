import Kernels.FA4Backward.Main.LoadReadBurst
import Kernels.FA4Backward.Main.PulseFinal

/-! # K and V waits end before both bursts of their gradient

For either gradient the unique test asks for phase 1. Account for the
additional test for the loader after the tcgen05 after-fence. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Pulse Load
open Load.Feed (prior_get)

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {j : Nat}

def waitIndex (D : Setup S) (t : S.Thread) (x : Grad) :=
  if x = .v then (release D t).length else
    (opening D t ++ burst t 2769 .v 0 ++ v0 D t ++ burst t 2800 .v 1 ++
      syncActs t 2811 ++ issue D t 2813 .v 1 ++ finishStrip t 2819).length

private theorem ready_at (D : Setup S) (t : S.Thread) (x : Grad) {a : Act}
    (ha : (ready t (if x = .v then 112 else 120))[j]? = some a) :
    (program D t)[waitIndex D t x+j]? = some a := by
  unfold program
  apply prior_get
  unfold path waitIndex
  by_cases v : x = .v
  · rw [ite_eq_left v] at ha ⊢
    iterate 8 apply prior_get
    exact Load.Feed.follow_get ha
  rw [ite_eq_right v] at ha ⊢
  iterate 4 apply prior_get
  rw [v1,← List.append_assoc _ _ (_ ++ _),← List.append_assoc]
  repeat rw [← List.append_assoc]
  exact Load.Feed.follow_get ha

theorem burst_past (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :
    waitIndex D t x + 1 < atBurst D t x s := by
  unfold waitIndex atBurst
  dsimp only
  simp only [opening,v1,ready,gate,List.length_append,List.length_cons,List.length_nil]
  split_ifs <;> omega

theorem loader_past (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :
    waitIndex D t .v + 3 < atBurst D t x s := by
  unfold waitIndex atBurst
  dsimp only
  simp only [opening,List.length_append,show (ready t 112).length = 4 by rfl,↓reduceIte]
  split_ifs <;> omega

def waitAt (D : Setup S) (t : S.Thread) (x : Grad) :=
  (statBook D t).baseAt (work D t)+waitIndex D t x

private theorem in_main (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12)
    (x : Grad) {a : Act} (ha : (ready t (if x = .v then 112 else 120))[j]? = some a) :
    (Main.actions D t)[waitAt D t x+j]? = some a := by
  have eq : Main.actions D t = (statBook D t).pre ++ (statBook D t).page (work D t) ++
      program D t := by
    simp only [Main.actions,role,ite_eq_right (not_lt.mpr hw.1),ite_eq_left hw.2,Compute.program,
      statBook,Book.page,lead,Compute.iterations,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq,waitAt,Book.baseAt,← List.length_append,Nat.add_assoc]
  exact Load.Feed.follow_get (ready_at D t x ha)

theorem location (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12) (x : Grad) :
    Series D t (if x = .v then 112 else 120) (fun _ => waitAt D t x) 1 ∧
    (Main.actions D t)[waitAt D t x+1]? = some Issuer.after :=
  ⟨⟨in_main D hw x (j:=0) (by cases x <;> rfl),fun _ h u => by omega,fun _ _ _ _ _ => by omega⟩,
   in_main D hw x (j:=1) rfl⟩

theorem proxy_at (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12)  :
    (Main.actions D t)[waitAt D t .v+3]? = some (fixed proxy) :=
  in_main D hw .v (j:=3) rfl

theorem loader_at (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12) :
    Series D t 328 (fun _ => waitAt D t .v+2) 1 :=
  ⟨in_main D hw .v (j:=2) rfl,fun _ h u => by omega,fun _ _ _ _ _ => by omega⟩

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.location
#print axioms Lachesis.Backward.Main.Final.proxy_at
