import Kernels.SparseScores.Grant
import Proofs.Kit.Warp.Idle

/-! # The kernel does not hang -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

variable {k : KLaunch} {d : KDecoded}

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (A : Hang k d runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m n c o : Nat} {x x' y : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread}
  (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k d runs P ts F' G b ≤ rk k d runs P ts F' G b')
include A hp hH hb hmin

/-- **The first wait of a run that stops for good is not blocked.** -/
theorem goes : ¬G.Blocked D H b := by
  obtain ⟨t, x, i, j, acc, h⟩ := A.halt hp hH hb
  have W := A.play hp hH
  rcases h.what with ⟨r, m, hs, hm, ha⟩ | ⟨hsite, -, s, v, rfl⟩
  · have hbl := h.blocks
    generalize hx : x.act = a at ha
    generalize ha9 : acc = a9 at ha
    cases ha with
    | heard hsite => subst ha9; exact (A.meet_goes hp hH hb hmin h (by rw [hx]; exact hsite)).not_blocked
    | last => subst ha9; exact (A.last_goes hp hH hb hmin h hx).not_blocked
    | barW => subst ha9; exact (A.gate_goes hp hH hb hmin h hx hs hm).not_blocked
    | wait => subst ha9; exact (A.wait_goes hp hH hb hmin h hs hx).not_blocked
    | grant h0 => subst ha9; exact A.grant_goes hp hH h hx h0
    | _ => subst ha9; cases hbl
  · exact (A.meet_goes hp hH hb hmin h hsite).not_blocked
end Hang

/-- **The kernel does not hang.** -/
theorem no_hang (h : Setup k d) : ¬(k.prog d).Hangs := by
  classical
  rintro ⟨runs, hsched, E, G, D, _, he, hh, calm, hend⟩
  replace hh := hh.whole
  have hr := Prog.Runs.of_post hsched hend
  choose z hz hzend using hend
  have key (t : Thread k) : ∃ p post ts F', Lane k d runs runs t p post ts F' (z t) := by
    obtain ⟨p, post, ts, F', h1, -, h2, h3⟩ := follow (follows h t).choose_spec (hz t)
    exact ⟨p, post, ts, F', h1, h2, h3, hz t, [], by simp, .inl rfl⟩
  choose P Q ts F' L using key
  have A : Hang k d runs G D P Q ts F' z := ⟨h, hr, he, hh, calm, L, fun t hall => ((hzend t (hh.done_if_no_wait fun b hb hbt => by
    obtain ⟨t', r', k', y, hy⟩ := hb.thread
    have : t' = t := by simpa [Exec.thOf, hy] using hbt
    subst this
    exact hb.1 (hall _ _ _ _ hy)))).resolve_right fun ⟨e, t', q, r, _, hev, _⟩ => he.noCancel (noCancel h) hr.1 e t' q r hev⟩
  obtain ⟨-, -, -, ⟨e0, he0, hne0⟩, H, hperf, hHadm, hwait⟩ := id hh
  obtain ⟨b0, hb0, -⟩ := hh.held e0 he0 hne0
  have hex : ∃ m b, G.WaitsAt D b ∧ rk k d runs P ts F' G b = m := ⟨_, b0, hb0, rfl⟩
  obtain ⟨b, hb, hm⟩ := Nat.find_spec hex
  exact A.goes hperf hHadm hb (fun b' hb' => hm ▸ Nat.find_min' hex ⟨b', hb', rfl⟩) (hwait b hb trivial)
#print axioms no_hang
end Lachesis.SparseScores.Pf
