import Kernels.MegaMoeEightGpus.BetweenSafe
import Kernels.MegaMoeEightGpus.BetweenKnown
import Kernels.MegaMoeEightGpus.FarewellRun
import Kernels.MegaMoeEightGpus.FarewellZero
import Kernels.MegaMoeEightGpus.Told14
import Kernels.MegaMoeEightGpus.SumsT
import Kernels.MegaMoeEightGpus.FineT
import Kernels.MegaMoeEightGpus.UsesAll
import Kernels.MegaMoeEightGpus.WriterEvents
import Kernels.MegaMoeEightGpus.JobsZ
import Kernels.MegaMoeEightGpus.PlacesC
import Kernels.MegaMoeEightGpus.PlacesR
import Kernels.MegaMoeEightGpus.ShortRun

/-! # What every run shows, before memory -/

namespace Lachesis.MegaMoeEightGpus

/-! ## What every run shows, first half: the calls open, the ranks are told, no line fails

`Begins` by induction on calls, from it the ranks' words for all calls (`Lone`), the experts' totals (`Sums`), and with them that no line of any launch fails. -/
section
open Front Exec

variable {S : Launches} {C : Calls}

namespace Run
variable (X : Run S C)

theorem Each.of {P : ∀ {k : Job}, World k C → Prop} (h : ∀ {k : Job} (W : World k C), P W) : X.Each P := fun _ _ _ => h _
theorem all_uses : X.Each Uses := .of X fun _ => World.uses
theorem all_begins : X.Each Begins := begins X.all_uses fun _ _ _ B ov => World.closes X.all_uses B (World.experts X.all_uses) ov
theorem all_lone : X.Lone := lone X.all_uses X.all_begins
theorem fenced : X.Fenced := all_fenced X.all_uses X.all_begins
theorem all_sums {k : Job} (W : World k C) : Sums W := World.sums_of W.X.all_lone
theorem all_counted : Counted X := counted_ X.all_uses X.all_begins

/-- **No line fails** in a whole run, of writers and kernels. -/
theorem no_fail (hx : S.prog.Executes X.all X.H) : ¬X.H.Failed := by
  rintro ⟨e, ⟨κ, t⟩, q, j', he⟩
  obtain ⟨n, m, rfl, h1⟩ := X.own_at he
  obtain ⟨κ', hκ, j, r, h | h⟩ := of_cases (Of.own he)
  · have hk : κ.val = writer j r := h
    obtain ⟨-, h2⟩ := writer_event hk r.isLt t he
    unfold WEvent at h2
    simp at h2
  · have hk : κ.val = kernel j r := h
    let W := X.at (k := ⟨S, κ⟩) (X.ksetup hk r.isLt)
    obtain ⟨i, n', rc, e1, h3, h4⟩ := World.own_pos (W := W) (t := t) he
    have h5 := W.fine_all (all_sums W) X.all_counted h3 (W.done_of hx t i)
    have h6 : rc.fails = true := by
      obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.1 h4
      exact StepOut.fails_iff.2 ⟨st, List.mem_of_getElem? h7, List.mem_of_getElem? h8⟩
    rw [h5] at h6; cases h6
end Run
end

/-! ## What every run shows, second half: the tiles' words open, counts and rows are read right, runs end

An ended kernel leaves zeros (`World.clears`), so by induction on calls each finds them (`all_opened`); then the ranks' counts and lists of rows are read as they were put (`all_totals`). -/
section
open Front Exec

/-- The private words that no line stores to. -/
def quietTabs : List (Nat × Nat) := [(60, 128), (3840, 17152), (40192, 4231936), (4234496, 8426240), (8431360, 16814848), (16817408, 21009152), (21013472, 21140224)]
set_option maxRecDepth 100000 in
theorem quiet_put : (quietTabs.all fun (lo, hi) => Nat.ble hi 325393152 && siteL.all fun x => Nat.ble x.2.2.2 lo || Nat.ble hi x.2.2.1) = true := by decide +kernel

theorem World.quiet {k : Job} {C : Calls} {W : World k C} {lo hi o : Nat} (hx : (lo, hi) ∈ quietTabs) (h : lo ≤ o ∧ o < hi) : Zeroed W o := .inl fun w hm hw hl => by
  have h0 := List.all_eq_true.1 quiet_put _ hx
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h0
  rcases World.put_site hm hw W.set.gpu hl with ⟨t, i, j, a, L, x, hx, h1, -, h2, h3⟩ | ⟨-, -, h⟩
  · have := List.all_eq_true.1 h0.2 x hx
    simp only [Bool.or_eq_true, ble_dec, decide_eq_true_eq] at this
    omega
  · have := h0.1; omega

/-- **What an ended kernel leaves in the rank's other words**: zeros. -/
theorem World.clears_all {k : Job} {C : Calls} {W : World k C} (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (ov : Over W) : Clears W := fun o h => by
  by_cases a1 : 28 ≤ o ∧ o < 60; · exact World.counters_zeroed U O ov a1.1 a1.2
  by_cases a2 : 21009152 ≤ o ∧ o < 21013472; · exact World.slices_zeroed U O ov a2.1 a2.2
  by_cases b1 : 37632 ≤ o ∧ o < 40192; · exact World.tiles_zeroed S O ov (.head _) b1
  by_cases b2 : 4231936 ≤ o ∧ o < 4234496; · exact World.tiles_zeroed S O ov (.tail _ (.head _)) b2
  by_cases b3 : 8426240 ≤ o ∧ o < 8431360; · exact World.tiles_zeroed S O ov (.tail _ (.tail _ (.head _))) b3
  by_cases b4 : 16814848 ≤ o ∧ o < 16817408; · exact World.tiles_zeroed S O ov (.tail _ (.tail _ (.tail _ (.head _)))) b4
  have : ∃ x ∈ quietTabs, x.1 ≤ o ∧ o < x.2 := by
    simp only [quietTabs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    omega
  obtain ⟨⟨lo, hi⟩, hx, h⟩ := this
  exact World.quiet hx h

variable {S : Launches} {C : Calls}
namespace Run
variable (X : Run S C)

theorem all_opened : X.Each Opened := opened X.all_uses X.all_begins fun _ _ _ O ov => World.clears_all X.all_uses (all_sums _) O ov
theorem each_sums : X.Each Sums := .of X fun W => all_sums W
theorem all_counts : X.Posted (counts C) := posted_counts X.all_uses X.all_opened X.each_sums
theorem all_slots : X.Posted (slots C) := posted_slots X.all_uses X.all_opened X.each_sums X.all_counted X.all_lone X.all_counts
theorem all_totals {k : Job} (W : World k C) : Totals W := World.totals_of W.X.all_lone W.X.all_counted W.X.all_counts W.X.all_slots
end Run

/-- **Every run ends**: one number bounds the records of every thread. -/
theorem short_all : ∃ n, ∀ {S : Launches} {C : Calls} (X : Run S C), S.prog.Executes X.all X.H → ∀ t, (X.all t).length ≤ n :=
  let ⟨n, hn⟩ := Run.short
  ⟨n, fun X hx => hn X hx fun κ h b => ⟨Run.all_sums _, World.counts_of X.all_lone X.all_counts, X.all_opened κ h b⟩⟩
end

end Lachesis.MegaMoeEightGpus
