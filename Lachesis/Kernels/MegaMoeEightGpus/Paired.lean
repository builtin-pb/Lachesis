import Kernels.MegaMoeEightGpus.Host
import Kernels.MegaMoeEightGpus.OrderPlaces
import Proofs.Kit.Warp.Arrivals

/-! # Where a step's accesses lie, for blocks in pairs

`Proofs/Kit/Warp/Footprint` says it of kernels whose blocks are alone. A paired allocation, a free, a product and a copy into Tensor Memory reach the other block's cells and its allocator, and the byte by which an address is handed on; none of these is a meeting's word. -/

namespace Lachesis.MegaMoeEightGpus.Paired
open Front Warp

variable {L : Type} [DecidableEq L] {ev : Env Reg L} {l₀ : L} {A : L → Prop} {μ : Nat} {s z : TState Reg} {r : StepOut L} {i : Instr Reg}

/-- An event beside a step's rendezvous: at places with `A`, or behind it an arrival or a wait at its word. -/
def Beside' (A : L → Prop) (ev : Env Reg L) (μ : Nat) (s : TState Reg) (sync late : Bool) : Ev L → Prop
  | .acc b => (∀ l ∈ b.fp, A l) ∨ (late = true ∧ sync = true ∧ b.fp = [ev.meet μ s.meets] ∧ ((∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨ ∃ sm n v, b.op = .read sm (.wait (.reached n)) v))
  | .meet .. => sync = false
  | _ => True

/-- A record's places have `A`, but for its one rendezvous' word, under membermask `μ`. -/
def Fp' (A : L → Prop) (ev : Env Reg L) (μ : Nat) (s : TState Reg) (r : StepOut L) : Prop :=
  (∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, A l) ∧
    ∃ pre sync post, r.own = pre ++ sync ++ post ∧ (sync = [] ∨ ∃ x ord told, sync = syncEvs ev s μ x ord told) ∧
      (∀ st ∈ pre, ∀ e ∈ st, Beside' A ev μ s (!sync.isEmpty) false e) ∧ ∀ st ∈ post, ∀ e ∈ st, Beside' A ev μ s (!sync.isEmpty) true e

/-- The surroundings with every meeting's word put at `l₀`. -/
abbrev unmet (ev : Env Reg L) (l₀ : L) : Env Reg L := { ev with meet := fun _ _ => l₀ }

theorem Fp.to' (h : Within (unmet ev l₀) A) (hf : Warp.Fp (Placed { ev with pair := none } i) { ev with pair := none } s (i.maskAt { ev with pair := none } s) r) : Fp' A ev (i.maskAt { ev with pair := none } s) s r := by
  obtain ⟨hu, pre, sync, post, he, hs, h1, h2⟩ := hf
  have pl : ∀ {wr l}, Placed { ev with pair := none } i wr l → A l := fun hp => placed_within (i := i) h hp
  have key : ∀ {sy la e}, Beside (Placed { ev with pair := none } i) { ev with pair := none } s (i.maskAt { ev with pair := none } s) sy la e → Beside' A ev (i.maskAt { ev with pair := none } s) s sy la e := by
    intro sy la e h
    cases e <;> try exact h
    exact h.imp_left fun h l hl => pl (h l hl)
  exact ⟨fun us hus b hb l hl => pl (hu us hus b hb l hl), pre, sync, post, he, hs, fun st hst e he => key (h1 st hst e he), fun st hst e he => key (h2 st hst e he)⟩

theorem meetStep_fp' {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev L))} {so : Option (TState Reg)}
    (hrest : ∀ st ∈ rest, ∀ e ∈ st, Beside' A ev (i.maskAt ev s) s true true e) (h : meetStep ev s i x ord told pick rest so ok = some (r, z)) : Fp' A ev (i.maskAt ev s) s r := by
  obtain ⟨-, rfl, -⟩ := meetStep_read h
  have hfail : ∀ st ∈ rest ++ [[.fail]], ∀ e ∈ st, Beside' A ev (i.maskAt ev s) s true true e := fun st hst e he =>
    (List.mem_append.1 hst).elim (hrest st · e he) fun hst => by
      rw [List.mem_singleton] at hst; subst hst; rw [List.mem_singleton] at he; subst he; trivial
  cases hk : MeetOk s told.ins && ok
  · exact ⟨by simp [StepOut.fail], [[meetEv ev s (i.maskAt ev s) x told.ins]], [], [[.fail]], by simp [StepOut.fail], .inl rfl, by simp [Beside', meetEv], by simp [Beside']⟩
  cases so
  · exact ⟨by simp [StepOut.fail], [], _, rest ++ [[.fail]], by simp [StepOut.fail], .inr ⟨x, ord, told, rfl⟩, by simp, by simpa [syncEvs] using hfail⟩
  · exact ⟨by simp, [], _, rest, by simp, .inr ⟨x, ord, told, rfl⟩, by simp, by simpa [syncEvs] using hrest⟩

theorem tcStep_fp' {x : Nat} {told : Told} {pick : Pick} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (hrest : ∀ rs, rest () = some rs → ∀ st ∈ rs, ∀ e ∈ st, Beside' A ev (i.maskAt ev s) s true true e) (hafter : ∀ st ∈ after, ∀ e ∈ st, Beside' A ev (i.maskAt ev s) s true true e)
    (h : tcStep ev s i x told pick rest after = some (r, z)) : Fp' A ev (i.maskAt ev s) s r := by
  unfold tcStep at h
  by_cases hl : ev.leads = true
  · simp only [hl, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hrs, h⟩ := h
    exact meetStep_fp' (fun st hst => (List.mem_append.1 hst).elim (hrest rs hrs st) (hafter st)) h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, List.nil_append] at h
    exact meetStep_fp' hafter h

/-- No meeting's word. -/
def NM (l : Loc) : Prop := ∀ o c w μ m, l ≠ (o, .meet c w μ m)

/-- **Where a step's accesses lie.** -/
theorem foot (h : Within (unmet ev l₀) A) (hv : Valid ev s r z) : ∃ μ, Fp' A ev μ s r := by
  unfold Valid at hv
  split at hv
  case h_2 => cases hv
  rename_i g i hc
  obtain ⟨told, pick, hst⟩ := hv
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
  obtain ⟨b, -, hst⟩ := hst
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, -⟩ := hst
    exact ⟨0, by simp, [], [], [], rfl, .inl rfl, by simp, by simp⟩
  | true =>
    simp only [↓reduceIte] at hst
    have plain : (∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, A l) → (∀ st ∈ r.own, ∀ e ∈ st, Beside' A ev 0 s false false e) → ∃ μ, Fp' A ev μ s r := fun h1 h2 =>
      ⟨0, h1, r.own, [], [], by simp, .inl rfl, h2, by simp⟩
    by_cases hp : pairLine i = false
    · rw [← step_unpaired hp] at hst
      exact ⟨_, Fp.to' h (Warp.instr_fp (env := { ev with pair := none, multi := [] }) rfl hst)⟩
    · cases i <;> simp only [pairLine, not_true_eq_false, Bool.true_eq_false, not_false_eq_true] at hp
      case multimem =>
        obtain ⟨as, rfl, -⟩ := (multimem_read hst).2.1
        refine plain (by simp) fun st hs e he => ?_
        obtain rfl := List.mem_singleton.1 hs
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
        exact .inl fun l hl => let ⟨f, hf, _, e⟩ := (multimem_names hst).2 _ hs b he l hl; h.multi f hf e
      case waitLoop | spin | casSpin =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
        casesm* _ ∧ _, ∃ _, _; subst_vars
        refine plain (by simp) (fun st hst e he => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl <;> (obtain rfl := List.mem_singleton.1 he; exact .inl (bytes_nm h ‹_›))
      case mma =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨x, -, ss, hs, _, -, f, -, us, hu, rfl, -⟩ := hst
        refine plain (fun u hu' b hb l hl => ?_) (fun st hst e he => ?_)
        · obtain ⟨j, -, hj⟩ := mapM_mem hu u hu'
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at hj
          obtain ⟨rs, hrs, c, hc, ds, hds, rfl⟩ := hj
          rcases List.mem_append.1 hb with hb | hb
          · obtain ⟨⟨⟨fp, op⟩, j⟩, hm, rfl⟩ := List.mem_map.1 hb
            exact mmaReads_nm h hs hrs _ (List.fst_mem_of_mem_zipIdx hm) l hl
          · split at hb
            · cases hb
            · rw [List.mem_singleton] at hb; subst hb
              exact mmaCells_nm h hs (List.mem_of_getElem? hc) hds l hl
        · rw [List.mem_singleton] at hst; subst hst
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; trivial
      case tcCp =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨_, -, _, -, _, -, _, -, ss, hs, us, hu, rfl, -⟩ := hst
        refine plain (fun u hu' b hb l hl => ?_) (fun st hst e he => ?_)
        · obtain ⟨⟨⟨c, q⟩, j⟩, hm, hj⟩ := mapM_mem hu u hu'
          simp only [Option.bind_eq_some_iff, Option.some.injEq, Option.map_eq_some_iff] at hj
          obtain ⟨ls, ⟨lss, hls, rfl⟩, cs0, h1, cs, h2, rfl⟩ := hj
          have hc : c ∈ ss := by
            have := List.fst_mem_of_mem_zipIdx hm
            simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at this
            obtain ⟨c', hc', _, -, rfl, -⟩ := this; exact hc'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · obtain ⟨fp, hfp, hl⟩ := List.mem_flatten.1 hl
            obtain ⟨_, -, h3⟩ := mapM_mem hls fp hfp
            simp only [Option.bind_eq_some_iff] at h3
            obtain ⟨_, -, h3⟩ := h3
            exact bytes_nm h h3 l hl
          · exact tms_nm h hs hc (locs_nm h h1) h2 l hl
        · rw [List.mem_singleton] at hst; subst hst
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; trivial
      case alloc a n =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨_, -, _, -, la, hla, _, -, ld, hld, ss, hs, hst⟩ := hst
        have hla' : A la := h.alloc _ hla
        have hand : ∀ p, ev.pair = some p → A p.hand := h.hand
        refine ⟨_, tcStep_fp' (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hst⟩
        · split at hrs
          · simp only [Option.pure_def, Option.some.injEq] at hrs
            subst hrs
            simp only [List.mem_append, List.mem_map, Option.mem_toList, List.mem_singleton] at hst
            rcases hst with (((⟨p, hp, rfl⟩ | rfl) | ⟨p, hp, rfl⟩) | rfl)
            · obtain rfl := List.mem_singleton.1 he; exact .inl (fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp)
            · obtain rfl := List.mem_singleton.1 he; exact .inl (bytes_nm h hld)
            · obtain rfl := List.mem_singleton.1 he; exact .inl (fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp)
            · obtain rfl := List.mem_singleton.1 he; exact .inr ⟨rfl, rfl, rfl, .inl ⟨_, _, rfl⟩⟩
          · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
            obtain ⟨_, -, cs, hcs, rfl⟩ := hrs
            simp only [List.mem_append, List.mem_cons, List.mem_map, Option.mem_toList, List.mem_singleton, List.not_mem_nil, or_false] at hst
            rcases hst with ((((((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | rfl) | hst) | rfl)
            · obtain rfl := List.mem_singleton.1 he; exact .inl (fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla')
            · obtain rfl := List.mem_singleton.1 he
              refine .inl fun l hl => ?_
              obtain ⟨row, hrow, hlr⟩ := List.mem_flatten.1 hl
              obtain ⟨c, hc, hrw⟩ := mapM_mem hcs row hrow
              obtain ⟨sp, hsp, hrw⟩ := Option.bind_eq_some_iff.1 hrw
              exact tms_nm h hs hc (span_nm h hsp) hrw l hlr
            · obtain rfl := List.mem_singleton.1 he; exact .inl (fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp)
            · obtain rfl := List.mem_singleton.1 he; exact .inl (fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp)
            · obtain rfl := List.mem_singleton.1 he; exact .inl (bytes_nm h hld)
            · split at hst
              · cases hst
              · simp only [List.mem_map, Option.mem_toList] at hst
                obtain ⟨p, hp, rfl⟩ := hst
                obtain rfl := List.mem_singleton.1 he; exact .inl (fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp)
            · obtain rfl := List.mem_singleton.1 he; exact .inr ⟨rfl, rfl, rfl, .inl ⟨_, _, rfl⟩⟩
        · rw [List.mem_singleton] at hst; subst hst
          obtain rfl := List.mem_singleton.1 he
          exact .inr ⟨rfl, rfl, rfl, .inr ⟨_, _, _, rfl⟩⟩
      case dealloc a n =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨_, -, _, -, _, -, la, hla, hst⟩ := hst
        have hla' : A la := h.alloc _ hla
        refine ⟨_, tcStep_fp' (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hst⟩
        · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
          obtain ⟨cs, hcs, rfl⟩ := hrs
          rw [List.mem_singleton] at hst; subst hst
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact .inl fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla'
          · exact .inl (span_nm h hcs)
        · obtain rfl := Env.mem_peerWait hst; obtain rfl := List.mem_singleton.1 he
          exact .inl fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla'
      case relinquish =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨la, hla, hst⟩ := hst
        have hla' : A la := h.alloc _ hla
        refine ⟨_, tcStep_fp' (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hst⟩
        · cases hrs
          rw [List.mem_singleton] at hst; subst hst
          obtain rfl := List.mem_singleton.1 he
          exact .inl fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla'
        · obtain rfl := Env.mem_peerWait hst; obtain rfl := List.mem_singleton.1 he
          exact .inl fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla'

section
variable (k : Job) (t : Thread k)

/-- What a thread names besides its meetings is no meeting's word. -/
theorem apart : Within (unmet (env k t) (k.own (.bar 0 0))) NM := by
  have fromLocate : ∀ {w al n l}, (env k t).locate w al n = some l → NM l := by
    intro w al n l h o c w' μ m e
    rw [env_locate] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    cases e
    exact placed_nm (ℓ := k.ℓ) (d := k.g.d) (t := t) (i := .exit) (wr := false) (.inl ⟨w, al, n, hp, fun h => by cases h⟩) c w' μ m rfl
  constructor
  · exact fromLocate
  · intro f hf al n l h; obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf h; rintro _ _ _ _ _ ⟨⟩
  · intro b; show NM ((env k t).bar b); rw [env_bar]; intro o c w μ m e; cases e
  · intro b; show NM ((env k t).round b); rw [env_round]; intro o c w μ m e; cases e
  · intro _ _ o c w μ m e; cases e
  · intro l h
    have h : (env k t).alloc = some l := h
    rw [env_alloc] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : some (if k.g.d.paired then Front.Loc.alloc (evenCta k.ℓ.clusters t.1) 2 else .alloc t.1 1) = some p := hp
    cases this
    split <;> (intro o c w μ m e; cases e)
  · intro l h
    have h : (env k t).wg = some l := h
    rw [env_wg] at h; cases h; intro o c w μ m e; cases e
  all_goals
    intro p h
    have h : (env k t).pair = some p := h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
  · intro o c w μ m e; cases e
  · intro l l' h o c w μ m e
    dsimp only at h
    split at h
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      cases e
      cases hl : l.2 <;> rw [hl] at hq <;> simp [pairOf] at hq
    · cases h

/-- **Where a step's accesses lie**: at no meeting's word but its own rendezvous'. -/
theorem foot_env {r : StepOut Loc} (hv : Valid (env k t) s r z) : ∃ μ, Fp' NM (env k t) μ s r := foot (apart k t) hv
end
end Lachesis.MegaMoeEightGpus.Paired
