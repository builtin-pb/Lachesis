import Kernels.AllReduceSgl.Run

/-! # From one launch to the later ones of its rank

A launch's threads wait, at their start or at line 10 of the script, for every earlier launch of their rank. So these have done all of their scripts (`ended`), what they did is seen (`seen`), and a sum's second wait hands what it has heard on to every later launch (`hands`), whether that starts at the sum's end or at the word that it may. -/

namespace Lachesis.AllReduceSgl
open Front Flow Exec

namespace Hist
open Host (base stop isSum Takes wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' : h.E} {a b k n : Nat} {x y : Ev (Option Nat × Loc)}

theorem cta (t : S.Thread) : h.X.cta t = (t.1.val, t.2.1.val) := by
  obtain ⟨_, _, _, _, _, hc, _⟩ := h.graph
  rw [hc]; rfl

theorem launchOf (t : S.Thread) : h.X.launchOf t = t.1.val := by
  obtain ⟨_, _, _, _, _, hc, hl, _⟩ := h.graph
  unfold Exec.launchOf; rw [hc, hl]; rfl

theorem At.thOf (he : h.At e t a k x) : h.X.thOf e = some t := by simp [Exec.thOf, he.ev]
theorem At.ctaOf (he : h.At e t a k x) : h.X.ctaOf e = (t.1.val, t.2.1.val) := by rw [ctaOf_own he.ev, cta]
theorem At.launchAt (he : h.At e t a k x) : h.X.launchAt e = t.1.val := by
  rw [← launchOf t]; unfold Exec.launchAt Exec.cluOf Exec.launchOf; rw [ctaOf_own he.ev]

/-- A launch waits for each earlier one of its rank: until it has ended, before its own start or at its wait. -/
theorem order (lt : u.1.val < t.1.val) (same : u.1.val % 8 = t.1.val % 8) : h.X.Prereq u t ∨ h.X.InFlight u t := by
  have o := ((h.launch t.1).1.order u.1).2 ⟨lt, same⟩
  unfold Prereq InFlight
  rw [launchOf, launchOf]
  change u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.prereqs) ∨ u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.inFlight)
  rw [List.getElem?_eq_getElem t.1.isLt]
  exact o

theorem start_mem (ht : 8 ≤ t.1.val) (o) : (0, one (.asyncWait .start)) ∈ h.script t o := Host.Line.mem _ _ (.start ht) (by simp)
theorem wait_mem (o) : (10, one (.asyncWait .grid)) ∈ h.script t o := Host.Line.mem _ _ .grid (by simp [far])

theorem At.begun (he : h.At e t a k x) (pos : 0 < a) (ht : 8 ≤ t.1.val) : ∃ w, h.At w t 0 0 (.asyncWait .start) ∧ h.X.po w e := by
  obtain ⟨w, hw⟩ := he.before (.inl pos) (start_mem ht _) (k := 0) rfl (List.mem_singleton_self _)
  exact ⟨w, hw, hw.po he (.inl pos)⟩

/-- **What an earlier launch of the rank did comes to the wait of a later one**, and by it to whatever that does. -/
theorem after (hu : h.X.thOf e = some u) (he : h.At e' t a k x) (big : 10 < a) (lt : u.1.val < t.1.val) (same : u.1.val % 8 = t.1.val % 8) :
    ∃ w, h.X.AfterGrid e w ∧ h.X.po w e' ∧ h.X.Awaits w ∧ h.X.launchAt w = h.X.launchAt e' := by
  rcases h.order lt same with p | p
  · obtain ⟨w, hw, po⟩ := he.begun (by omega) (by omega)
    exact ⟨w, ⟨u, hu, t, hw.thOf, .inl ⟨⟨_, _, _, hw.ev⟩, p⟩⟩, po, ⟨_, _, _, _, hw.ev, .inl rfl⟩, by rw [hw.launchAt, he.launchAt]⟩
  · obtain ⟨w, hw⟩ := he.before (.inl big) (wait_mem _) (k := 0) rfl (List.mem_singleton_self _)
    exact ⟨w, ⟨u, hu, t, hw.thOf, .inr ⟨⟨_, _, _, hw.ev⟩, p⟩⟩, hw.po he (.inl big), ⟨_, _, _, _, hw.ev, .inr rfl⟩, by rw [hw.launchAt, he.launchAt]⟩

/-! ## No event is the tensor cores', none asks for an end -/

theorem no_request {q r} : h.X.ev e ≠ .own t q k (.issue (.tryCancel r)) := by
  intro he
  obtain ⟨m, j, rfl, hm⟩ := h.own he
  simp only [ownAt, Option.bind_eq_some_iff] at hm
  obtain ⟨rec_, hr, st, hs, hj⟩ := hm
  obtain ⟨z, hz⟩ := h.issued.1 t
  obtain ⟨s, b, hv⟩ := TopkMask.issued_at hz hr
  have no : (S.prog.env t).NoCancel := by
    intro g a mb cm hm
    rw [h.code] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact Bool.false_ne_true (List.all_eq_true.1 (texts_check (dec h.toHost t.1)).2.2.2.2.2.1 _ hm)
    · split at hm <;> simp at hm
  have hnc : rec_.NoCancel := by
    rcases hv with hv | hv
    · exact hv.noCancel no
    · cases hv with
      | error => intro st hs x; simp [StepOut.fail] at hs; subst hs; simp
      | unset _ _ _ d _ =>
        intro st hs x
        rcases List.mem_append.1 hs with hs | hs
        · exact d.noCancel no st hs x
        · simp at hs; subst hs; simp
  exact hnc st (List.mem_of_getElem? hs) r (List.mem_of_getElem? hj)

/-! ## An ended launch -/

theorem label_le {r : Rec} {o} (m : (a, r) ∈ h.script t o) : a ≤ stop t := by
  have f : far = 2 ^ 40 := rfl
  have R := h.toHost.rounds_le t
  cases h.toHost.line t m with
  | param hm =>
    unfold Host.script at m
    unfold stop
    split at m
    · rw [ite_eq_left ‹_›]; simp at hm; omega
    · rw [ite_eq_right ‹_›]
      have := (List.mem_append.1 m).imp (fun m => show a = 0 by unfold Host.begin at m; split at m <;> simp at m; exact m.1) fun m => m
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq] at this hm
      rcases this with _ | ⟨_, -⟩ | ⟨_, -⟩ | ⟨_, -⟩ | ⟨_, -⟩ | ⟨_, -⟩ | m | ⟨_, -⟩ <;> try omega
      split at m <;> simp at m
      omega
  | arrive hk A | take hk A | look hk A => rw [Host.stop_sum t A.1]; unfold base; split <;> omega
  | «alias» A | release A | go A => rw [Host.stop_sum t A.1]; omega
  | gather A | scatter A | bar0 A | bar1 A => rw [Host.stop_sum t A]; omega
  | first A | fetch A | put A => rw [Host.stop_copy t A]; omega
  | start | grid => unfold stop; split <;> omega
  | exit => exact le_rfl

theorem stop_mem (o) : (stop t, one .exit) ∈ h.script t o := Host.Line.mem _ _ .exit (by unfold stop; have : far = 2 ^ 40 := rfl; split <;> simp <;> omega)

/-- An end is the last action. -/
theorem At.last (he : h.At e t a k .exit) : a = stop t := by
  obtain ⟨r, m, st, hs, hx⟩ := he.script
  have hs := List.mem_of_getElem? hs
  cases h.toHost.line t m with
  | exit => rfl
  | bar0 | bar1 => unfold bar at hs; split at hs <;> simp [met, unmet, syncEvs, meetEv, barEvs] at hs <;> casesm* _ ∨ _ <;> subst st <;> simp at hx
  | _ => simp [arg, one, letGo, arrive, take, add, look, gather, scatter, fetch, put] at hs <;> (try casesm* _ ∨ _) <;> subst st <;> simp at hx

/-- **An ended thread has done its whole script.** -/
theorem ended (he : h.X.Ended (fun _ => True) t) {r : Rec} {st} (m : (a, r) ∈ h.script t (h.o t)) (hs : r.own[k]? = some st) (hx : x ∈ st) : ∃ e, h.At e t a k x := by
  obtain ⟨e, -, ⟨q, n, he⟩ | ⟨_, _, _, _, he, _⟩⟩ := he
  · obtain ⟨b, hb⟩ := at_of he
    obtain rfl := hb.last
    rcases Nat.lt_or_eq_of_le (label_le m) with lt | rfl
    · exact hb.before (.inl lt) m hs hx
    · obtain rfl := unique m (stop_mem _)
      obtain ⟨_, m', st', h1, h2⟩ := hb.script
      obtain rfl := unique m' (stop_mem _)
      rcases n with _ | n <;> simp [one] at h1
      rcases k with _ | k <;> simp [one] at hs
      subst hs; obtain rfl := List.mem_singleton.1 hx
      exact ⟨e, hb⟩
  · exact (no_request he).elim

/-- A launch that a later one of its rank has waited for has ended. -/
theorem past (he : h.At e t a k x) (big : 10 < a) (lt : u.1.val < t.1.val) (same : u.1.val % 8 = t.1.val % 8) : h.X.Ended (fun _ => True) u := by
  rcases h.order lt same with p | p
  · obtain ⟨w, hw, -⟩ := he.begun (by omega) (by omega)
    exact h.ok.gridsEnded.1 w u ⟨t, hw.thOf, .inl ⟨⟨_, _, _, hw.ev⟩, p⟩⟩
  · obtain ⟨w, hw⟩ := he.before (.inl big) (wait_mem _) (k := 0) rfl (List.mem_singleton_self _)
    exact h.ok.gridsEnded.1 w u ⟨t, hw.thOf, .inr ⟨⟨_, _, _, hw.ev⟩, p⟩⟩

/-- No action is a tensor core's, and all proxies are the generic one. -/
theorem At.plain (he : h.At e t a k x) : h.X.tcgen05 e = false ∧ h.X.proxy e = .generic := by
  obtain ⟨r, m, st, hs, hx⟩ := he.script
  have hs := List.mem_of_getElem? hs
  have ev := he.ev
  cases h.toHost.line t m with
  | bar0 | bar1 => unfold bar at hs; split at hs <;> simp [met, unmet, syncEvs, meetEv, barEvs] at hs <;> casesm* _ ∨ _ <;> subst st <;> simp at hx <;> (try casesm* _ ∨ _) <;> subst x <;> simp [tcgen05, proxy, ev]
  | gather | fetch =>
    obtain rfl := List.mem_singleton.1 hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    simp [tcgen05, proxy, ev]
  | scatter | put =>
    obtain rfl := List.mem_singleton.1 hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    simp [tcgen05, proxy, ev]
  | _ => simp [arg, one, letGo, arrive, take, add, look] at hs <;> (try casesm* _ ∨ _) <;> subst st <;> simp at hx <;> subst x <;> simp [tcgen05, proxy, ev]

theorem At.path (he : h.At e t a k x) (he' : h.At e' t b n y) (lt : a < b ∨ a = b ∧ k < n) : h.X.BasePath e e' :=
  (CausalPo.ordinary (he.po he' lt) he.plain.1 he'.plain.1).base

/-- **What an earlier launch of the rank did is seen by a later one.** -/
theorem seen (hu : h.X.thOf e = some u) (he : h.At e' t a k x) (big : 10 < a) (lt : u.1.val < t.1.val) (same : u.1.val % 8 = t.1.val % 8) : h.X.Cause e e' := by
  obtain ⟨w, g, p, aw, l⟩ := after hu he big lt same
  exact g.visible (.single (CausalPo.ordinary p aw.plain he.plain.1).edge) l (by simp [he.plain.2])

theorem same_thread {t u : S.Thread} (h1 : u.1 = t.1) (h2 : u.2.1.val = t.2.1.val) (h3 : u.2.2.val = t.2.2.val) : u = t := TopkMask.History.thread_inj _ h1 h2 h3

/-- The word that later launches may start is one of a kind in its block. -/
theorem trigger {g} {f : Bool} (hg : h.X.Triggers f g) (hc : h.X.ctaOf g = h.X.cta t) (T : Takes t) : h.At g t (far + 25) 0 (.launchDependents f) := by
  obtain ⟨u, q, k, hg⟩ := hg
  obtain ⟨a, ha⟩ := at_of hg
  rw [ctaOf_own hg, cta, cta] at hc
  obtain ⟨c1, c2⟩ := Prod.mk.inj hc
  obtain ⟨r, m, st, hs, hx⟩ := ha.script
  have T' : Takes u ∧ a = far + 25 ∧ k = 0 := by
    have hs' := List.mem_of_getElem? hs
    cases h.toHost.line u m with
    | go T' =>
      refine ⟨T', rfl, ?_⟩
      rcases k with _ | k <;> [rfl; simp [letGo, one] at hs]
    | first no => exact (no (show u.1.val % 24 / 8 = 1 by rw [c1]; exact T.1)).elim
    | bar0 | bar1 => unfold bar at hs'; split at hs' <;> simp [met, unmet, syncEvs, meetEv, barEvs] at hs' <;> casesm* _ ∨ _ <;> subst st <;> simp at hx
    | _ => simp [arg, one, arrive, take, add, look, gather, scatter, fetch, put] at hs' <;> (try casesm* _ ∨ _) <;> subst st <;> simp at hx
  obtain ⟨T', rfl, rfl⟩ := T'
  obtain rfl := same_thread (Fin.ext c1) c2 (by rw [T'.2, T.2, c1])
  exact ha

theorem device (h : Hist S) (t : S.Thread) : S.host.device t.1.val = t.1.val % 8 := by
  change ((S.launches[t.1.val]?).elim _ _ : Nat) = _
  rw [List.getElem?_eq_getElem t.1.isLt]
  exact (h.launch t.1).1.device

/-- **What a sum's last wait has heard is handed on to every later launch of the rank**, by way of its start. -/
theorem hands (T : Takes t) (he : h.At e t a k x) (sm : a < far + 24) (he' : h.At e' u b n y) (pos : 0 < b) (lt : t.1.val < u.1.val) (same : t.1.val % 8 = u.1.val % 8) :
    ∃ w, h.X.IsStart w ∧ h.X.BasePath e w ∧ h.X.BasePath w e' := by
  obtain ⟨w, hw, po⟩ := he'.begun pos (by omega)
  refine ⟨w, ⟨_, _, _, hw.ev⟩, ?_, (CausalPo.ordinary po hw.plain.1 he'.plain.1).base⟩
  rcases h.order lt same with p | p
  · have wf : h.X.WaitsFor w t := ⟨u, hw.thOf, .inl ⟨⟨_, _, _, hw.ev⟩, p⟩⟩
    obtain ⟨f, hf⟩ := ended (h.ok.gridsEnded.1 w t wf) (stop_mem _) (k := 0) rfl (List.mem_singleton_self _)
    exact .tail (he.path hf (.inl (by rw [Host.stop_sum t T.1]; omega))) (AfterGrid.edge ⟨t, hf.thOf, wf⟩ ⟨_, _, _, hw.ev⟩)
  · have go : ∃ g, h.At g t (far + 25) 0 (.launchDependents true) := by
      rcases h.ok.gridsEnded.2 w t u ⟨_, _, _, hw.ev⟩ hw.thOf p with ⟨g, -, hg, hc⟩ | ⟨en, no⟩
      · exact ⟨g, trigger hg hc T⟩
      · obtain ⟨g, hg⟩ := ended en (Host.Line.mem _ _ (.go T) (by simp [far])) (k := 0) rfl (List.mem_singleton_self _)
        cases hb : ((h.o t (far + 25)).2.num 0 != 0) with
        | false => rw [hb] at hg; exact (no g trivial ⟨_, _, _, hg.ev⟩ (ctaOf_own hg.ev)).elim
        | true => rw [hb] at hg; exact ⟨g, hg⟩
    obtain ⟨g, hg⟩ := go
    obtain ⟨f, hf⟩ := hg.before (.inl (show far + 24 < far + 25 by omega)) (Host.Line.mem _ _ (.release T) (by simp [far])) (k := 0) rfl (List.mem_singleton_self _)
    refine .tail (he.path hf (.inl sm)) fun _ => .inr (.inr (.inr (.inr (.inr (.inr ⟨?_, ?_, ?_, ⟨_, _, _, hw.ev⟩, g, t, u, hf.po hg (.inl (by omega)), ⟨_, _, _, hg.ev⟩, hf.thOf, hw.thOf, p⟩)))))
    · simp [rel, hf.ev]
    · simp [Writes, acc?, hf.ev]
    · have : h.X.scope? f = some .gpu := by simp [scope?, hf.ev]
      rw [ScopeIncludes, this]
      change S.host.device (h.X.launchAt f) = S.host.device (h.X.launchAt w)
      rw [hf.launchAt, hw.launchAt, h.device, h.device, same]

end Hist
end Lachesis.AllReduceSgl
