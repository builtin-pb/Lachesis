import Kernels.AllReduceSglOneFence.Stall
import Proofs.Exist.Ended

/-! # SGLang's sum over eight GPUs: the claim

What the call is and what the host gives: `host.md`, `Contract.lean`. `claim` is here, `results` in `Results.lean`.

1. **What a thread does** is a list of actions with growing labels, a wait or a loop written once (`Kernel`); the two texts follow it line by line (`Walk`, `Follow`), so each event of a run has a thread and a label (`Run`).
2. **Across launches.** A launch sees all that the rank did before it (`Order`), a block's threads all that any did before their barrier (`Bar`).
3. **The count.** The word for all ranks holds the arrivals, 7 before a sum and 8 after it, less 15 for each call taken (`Word`). So behind a wait that has passed in call `j`, counted from 0, there are 15 `j` + 7 arrivals or 15 `j` + 15 (`Count.enough`); and one of a rank that is ahead has behind it, by induction on base causality, every rank's arrival at this wait (`Count.heard`). No arrival stands for another that is still to come. A rank's own word, where its 32 blocks meet, is counted alike (`Count.joined`).
4. **Safe.** Hence the rounds come after all copies in of their call and before all that a rank does next (`Rounds`): two accesses to a byte are in order (`Races`), and what is read has been written (`Feed`, `Safe`). In a hang the least wait of the first launches that have not ended has all that it waits for (`Final`, `Stall`). A safe program has a run that ends (`Launches.realizable`).
5. **What it computes** (`Results`). In `time`, eight launches after eight and loads before stores, a byte's stores come one by one; so a load takes the last before it (`Values`), and a number can be followed from the summands to the outputs. At the end the two words have had 15 arrivals and 32 for each call, and as many taken: zero (`Final`). -/

namespace Lachesis.AllReduceSglOneFence
open Front Exec

variable {S : Launches}

/-- A thread takes no more steps than its text allows. -/
theorem Hist.length_le (h : Hist S) (hx : S.prog.Executes h.runs h.X) (t : S.Thread) : (h.runs t).length ≤ 1002 := by
  refine (Script.trace (h.follows t) (h.script_inc t) (h.final_spec t)).1.resolve_right ?_
  rintro ⟨j, _, hz, m, p, w, off, v, hq, -, rfl, ne⟩
  obtain ⟨e, he⟩ := hx.own_event (t := t) (i := j) (k := 0) (j := 0) (x := .acc ⟨par t.1 p.name w off, .read .weak .ret v⟩) (by rw [ownAt, hz]; rfl)
  exact ne (h.param_load hq he)

theorem Host.safe (H : Host S) : S.prog.Safe := by
  refine ⟨⟨1002, fun runs hi E X he ok => ?_⟩, no_hang H⟩
  let h := Hist.whole H hi he ok
  obtain ⟨-, right, rest⟩ := Hist.right (h := h) he
  exact ⟨h.length_le he, right, fun all bad => bad.elim right fun b => b.elim (rest all).1 (rest all).2⟩

set_option maxRecDepth 100000 in
theorem no_copies : [sumK, copyK].all (fun d => d.body.all fun p => match p.2 with | .cpBulk .. => false | _ => true) = true := by decide +kernel

theorem Host.realizable (H : Host S) : Realizable S.prog := by
  refine Launches.realizable H.ha ?_ ?_ ?_ ?_ ?_ H.safe
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, copyText.decoded⟩
    · obtain rfl := List.mem_singleton.1 hd; exact ⟨_, text.decoded⟩
  · exact fun d hd => (Hist.texts_check (by simp at hd; exact hd.symm)).1
  · intro g hg p hp
    obtain ⟨κ, hκ, rfl⟩ := List.getElem_of_mem hg
    have := (H.launch ⟨κ, hκ⟩).1.tensorMaps
    change S.launches[κ].ℓ.maps = [] at this
    rw [this] at hp; cases hp
  · intro g hg i j hi hj e
    obtain ⟨κ, hκ, rfl⟩ := List.getElem_of_mem hg
    have L := (H.launch ⟨κ, hκ⟩).1
    have T := H.hc.tensors (κ / 24) (H.call_lt ⟨κ, hκ⟩) (κ % 8) (by omega)
    have T1 := (T.1 _ (.head _)).1; have T2 := (T.1 _ (.tail _ (.head _))).1
    have len := congrArg List.length L.held
    simp only [List.length_map, maps, List.length_append, List.length_range, List.length_cons, List.length_nil] at len
    change S.launches[κ].ℓ.allocs.length = 18 at len
    have m : ∀ {i}, i < 18 → S.launches[κ].memory i = if i < 16 then i else if i = 16 then H.C.input (κ / 24) (κ % 8) else H.C.output (κ / 24) (κ % 8) := fun {i} hi => by
      refine L.memories i _ ?_
      interval_cases i <;> rfl
    rw [m (by omega), m (by omega)] at e
    split_ifs at e <;> omega
  · intro _ _ _ _ _ _ t s _ _ _ _ g dw sw dst src sz mb cm two n line
    have := List.all_eq_true.1 no_copies S.launches[t.1].d (by rcases Hist.dec H t.1 with e | e <;> rw [e] <;> simp)
    exact (Bool.false_ne_true (List.all_eq_true.1 this _ (List.mem_of_getElem? line))).elim

theorem decoded : texts.mapM (decodeKernelText · (dependent := true)) = .ok [copyK, sumK] := by
  simp only [texts, List.mapM_cons, List.mapM_nil, text.decoded, copyText.decoded]
  rfl

/-- **Every program that the contract admits is safe, and some run of it comes to its end.** -/
theorem claim : LaunchesClaim texts Hosted := by
  obtain ⟨ds, e, c, d, rfl, sample⟩ := sample_admits
  obtain ⟨rfl, rfl⟩ : copyK = c ∧ sumK = d := by simpa using Except.ok.inj (decoded.symm.trans e)
  refine ⟨_, decoded, ?_, ⟨_, sample, _, sample_contract _ _⟩, fun S ha ⟨C, hc⟩ => ?_⟩
  · decide +kernel
  · exact ⟨Host.safe ⟨C, hc, ha⟩, Host.realizable ⟨C, hc, ha⟩⟩

end Lachesis.AllReduceSglOneFence
#print axioms Lachesis.AllReduceSglOneFence.claim
