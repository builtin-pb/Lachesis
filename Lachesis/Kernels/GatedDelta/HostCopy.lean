import Kernels.GatedDelta.HostTile
import Proofs.Kit.Copy

/-! # The two copy directions

A load writes all 8192 shared bytes. The store drops the pairs with no global destination. Both tests use the row count in the acquired descriptor.
-/

namespace Lachesis.GatedDelta
open Front

def inside (n t : Nat) := idx.filter (fun i => t + i.1 < n)
def outside (n t : Nat) := idx.filter (fun i => ¬ t + i.1 < n)

theorem tile_length (k : KLaunch) (j : Fin 4) (n h t u sh : Nat) :
    (tile k j n h t u sh).length = 8192 := by rw [tile, List.length_map, idx_length]

theorem tile_store (k : KLaunch) (n h t u sh : Nat) :
    ((tile k 3 n h t u sh).filterMap fun (g, a) => g.map (some a, ·)) =
    (inside n t).map (fun i => (some (sh + spot i.1 i.2.1 i.2.2), gaddr k 3 h t u i)) := by
  unfold tile inside
  generalize idx = I
  induction I with
  | nil => rfl
  | cons i I ih =>
    by_cases hi : t + i.1 < n <;> simp [hi, ih]

theorem tile_real (k : KLaunch) (j : Fin 4) (n h t u sh : Nat) :
    (tile k j n h t u sh).filter (·.1.isSome) =
    (inside n t).map (fun i => (some (gaddr k j h t u i), sh + spot i.1 i.2.1 i.2.2)) := by
  unfold tile inside
  generalize idx = I
  induction I with
  | nil => rfl
  | cons i I ih =>
    by_cases hi : t + i.1 < n <;> simp [hi, ih]

theorem tile_padding (k : KLaunch) (j : Fin 4) (n h t u sh : Nat) :
    (tile k j n h t u sh).filter (·.1.isNone) =
    (outside n t).map (fun i => (none, sh + spot i.1 i.2.1 i.2.2)) := by
  unfold tile outside
  generalize idx = I
  induction I with
  | nil => rfl
  | cons i I ih =>
    by_cases hi : t + i.1 < n <;> simp only [List.map_cons, List.filter_cons, ih, decide_eq_true_eq] <;> simp [hi]

namespace Setup
variable {k : KLaunch} {d : KDecoded} (s : Setup k d) (p : Thread k)
    {z : TState Reg} {cs : List (Src Reg)} {n h t u o a : Nat}
include s

theorem copies_in {j : Fin 4}
    (hc : cs.mapM (fun c => (z.val (env k d p) c).map (toInt 32)) = some (coords j h t u))
    (hh : h < 32) (hu : u < 2) (ho : o + 8192 ≤ smBytes) (hs : o % 1024 = 0) :
    (env k d p).copies z (.sp .shared) (.sp .global) (adr o) a (some (view k j n)) (.tile [cs]) =
      some (tile k j n h t u (adr o)) := by
  have ha := s.view_alloc p j n
  have hd := s.own p (w := .sp .shared) (.inl rfl) (o := o) (al := 128) (by omega) (by omega) (by decide)
  have him : (view k j n).im2col = none := by fin_cases j <;> rfl
  simp only [Env.copies_tile, hc, Option.bind_eq_bind, Option.bind_some, ha, him, hd,
    Option.isSome_some, guard, ↓reduceIte, true_and]
  exact s.view_bytes j n t hh hu (by unfold adr; omega)

theorem copies_out
    (hc : cs.mapM (fun c => (z.val (env k d p) c).map (toInt 32)) = some (coords 3 h t u))
    (hh : h < 32) (hu : u < 2) (ho : o + 8192 ≤ smBytes) (hs : o % 1024 = 0) :
    (env k d p).copies z (.sp .global) (.sp .shared) a (adr o) (some (view k 3 n)) (.tile [cs]) =
      some ((inside n t).map (fun i => (some (adr o + spot i.1 i.2.1 i.2.2), gaddr k 3 h t u i))) := by
  have ha := s.view_alloc p 3 n
  have hd := s.own p (w := .sp .shared) (.inl rfl) (o := o) (al := 128) (by omega) (by omega) (by decide)
  have him : (view k 3 n).im2col = none := rfl
  have hpad : (view k 3 n).pad = 0 := rfl
  have he : (view k 3 n).endsWhole ((coords 3 h t u).headD 0) := view_endsWhole k 3 n hu
  have hr : ∀ c ∈ coords 3 h t u, 0 ≤ c := by simp [coords]; omega
  have hb := s.view_bytes 3 n t hh hu (sh := adr o) (by unfold adr; omega)
  simp only [Env.copies_tile, hc, Option.bind_eq_bind, Option.bind_some, ha, him, hd, he, hpad, hb,
    Option.isSome_some, Win.sp.injEq, guard, reduceCtorEq, ↓reduceIte, true_and, Option.pure_def, tile_store]
  rw [ite_eq_left hr, Option.bind_some]

end Setup
end Lachesis.GatedDelta
