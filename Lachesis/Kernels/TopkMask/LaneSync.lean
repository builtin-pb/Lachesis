import Kernels.TopkMask.LaneOrdinal
import Kernels.TopkMask.LaneHistory

/-! # Ordering an arrival and a wait by meeting number

The returned wait is on the phase read by its thread's own arrival,
which precedes it in the record. Within one CTA the sites are uniform.
Deleting the shuffles therefore preserves the required order.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec
variable {S : Launches} {H : History S} {t u : S.Thread} {a b : H.E}
    {x y : Ev (Option Nat × Loc)} {sites : S.Thread → Nat → Nat}
    {i j k m n p q : Nat} {v w : Told}

theorem only_event {r : Record} {runs} {E : Type} {a : E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    (hx : S.prog.ExecutesUpTo runs G) (he : G.ev a = .own t (t,i) k x)
    (hr : (runs t)[i]? = some r) (hy : r.own[k]? = some [y]) : x = y := by
  obtain ⟨_,_,_,hn,_⟩ := hx
  obtain ⟨i',j,eq,_,hx⟩ := Prog.own_name hn he
  have hn : i' = i := congrArg Prod.snd eq.symm
  subst i'
  rw [ownAt,hr,Option.bind_some,hy,Option.bind_some] at hx
  exact List.mem_singleton.mp (List.mem_of_getElem? hx)

theorem arrives (ha : H.X.ev a = .own t (t,i) 2 x)
    (hr : (H.runs t)[i]? = some (Bar.arrival (S.prog.env t) p m v)) :
    H.X.Arrives ((S.prog.env t).bar 0) 0 1024 1 t a := by
  have he := only_event H.graph ha hr (y := .acc ⟨[(S.prog.env t).bar 0],
    .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 1024 1) none (v.own 2)⟩) rfl
  subst x
  exact ⟨_,_,_,ha⟩

theorem waits
    (hb : H.X.ev b = .own t (t,i) 3 x)
    (hr : (H.runs t)[i]? = some (Bar.arrival (S.prog.env t) p m v)) :
    H.X.WaitsOn ((S.prog.env t).bar 0) (H.barIndex t i) t b := by
  let lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
      ((S.prog.env t).bar 0) := by rw [History.bar]; infer_instance
  have he := only_event H.graph hb hr (y := .acc ⟨[(S.prog.env t).bar 0],
    .read (.strong .acquire .cta) (.wait (.past (v.own 2).phase)) (v.own 3)⟩) rfl
  subst x
  have arr : ownAt H.runs t i 2 0 = some (.acc ⟨[(S.prog.env t).bar 0],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 1024 1) none (v.own 2)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨a,ha⟩ := H.earlier hb (.inr ⟨rfl,by decide⟩) arr
  have phase := (H.barWord t).phase H.ok (arrives ha hr)
  have eq : (v.own 2).phase = H.barIndex t i := by
    simpa [rv,acc?,Op.rv?,History.barOrdinal,ha] using phase
  rw [← eq]
  exact ⟨_,_,_,hb⟩

end Lachesis.TopkMask.Lane
