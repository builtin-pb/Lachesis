import Proofs.Snapshot.Fp8Cast.Pipeline.Cells

/-! # Updates in a line

The atomic updates of one number, and nothing else writing it: coherence puts them in a line, the first reading what was
there at the start, each later one the update before it, and the last is what stays. -/

namespace Lachesis.Exec
variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

structure Updates (G : Exec I E) (fp : List I.Loc) (A : Finset E) : Prop where
  some : fp ≠ []
  act : ∀ a ∈ A, G.fp a = fp ∧ G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a
  atomic : ∀ a ∈ A, ∀ b ∈ A, G.AtomicWith a b
  only : ∀ w l, G.Writes w → ¬G.IsInit w → l ∈ fp → G.In w l → w ∈ A
  start : ∀ w l, G.IsInit w → l ∈ fp → G.In w l → ∃ n, G.wv w = .num n
  num : ∀ a ∈ A, (∃ n, G.rv a = .num n) → ∃ n, G.wv a = .num n

namespace Updates
variable {fp : List I.Loc} {A : Finset E} (h : G.Updates fp A) (ad : G.Admitted)
include h ad

private theorem total {a b : E} (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b) : G.co a b ∨ G.co b a := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h.some
  exact ad.wf.co_total a b (h.act a ha).2.2.1 (h.act b hb).2.2.1 ⟨l,by rw [Exec.In,(h.act a ha).1]; exact hl,by rw [Exec.In,(h.act b hb).1]; exact hl⟩ ne

private theorem trans {a b c : E} (ha : a ∈ A) (hc : c ∈ A) (h1 : G.co a b) (h2 : G.co b c) : G.co a c := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h.some
  exact ad.wf.co_trans _ _ _ h1 h2 ⟨l,by rw [Exec.In,(h.act a ha).1]; exact hl,by rw [Exec.In,(h.act c hc).1]; exact hl⟩

private theorem top [DecidableEq E] (B : Finset E) (sub : B ⊆ A) (ne : B.Nonempty) : ∃ m ∈ B, ∀ a ∈ B, a = m ∨ G.co a m := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a,by simp,fun b hb => .inl (by simpa using hb)⟩
  | cons a s ha ne ih =>
    have sub' := (Finset.cons_subset.mp sub)
    obtain ⟨m,hm,all⟩ := ih sub'.2
    rcases h.total ad sub'.1 (sub'.2 hm) (by rintro rfl; exact ha hm) with c|c
    · exact ⟨m,by simp [hm],fun b hb => by rcases Finset.mem_cons.mp hb with rfl|hb; exacts [.inr c,all b hb]⟩
    · refine ⟨a,by simp,fun b hb => ?_⟩
      rcases Finset.mem_cons.mp hb with rfl|hb
      · exact .inl rfl
      · rcases all b hb with rfl|c'
        · exact .inr c
        · exact .inr (h.trans ad (sub'.2 hb) sub'.1 c' c)

private theorem line [DecidableEq E] (n : Nat) : ∀ B ⊆ A, B.card = n → (∀ a ∈ B, ∀ b ∈ A, G.co b a → b ∈ B) →
    ∃ us : List E, us.Nodup ∧ (∀ a, a ∈ us ↔ a ∈ B) ∧ us.IsChain (fun w r => ∀ l, G.In r l → G.rf w l r) ∧
      (∀ u ∈ us.head?, ∀ l ∈ fp, ∃ s, G.IsInit s ∧ G.rf s l u) ∧ (∀ u ∈ us.getLast?, ∀ a ∈ B, a = u ∨ G.co a u) ∧
      ∀ a ∈ B, ∃ n, G.rv a = .num n := by
  induction n with
  | zero =>
    intro B _ hc _
    obtain rfl := Finset.card_eq_zero.mp hc
    exact ⟨[],by simp⟩
  | succ n ih =>
    intro B sub hc down
    obtain ⟨m,hm,all⟩ := h.top ad B sub (Finset.card_pos.mp (by omega))
    have mA := sub hm
    obtain ⟨us,nd,mem,chain,first,last,nums⟩ := ih (B.erase m) ((Finset.erase_subset _ _).trans sub) (by rw [Finset.card_erase_of_mem hm]; omega) (by
      intro a ha b hb c
      obtain ⟨ne,ha'⟩ := Finset.mem_erase.mp ha
      refine Finset.mem_erase.mpr ⟨?_,down a ha' b hb c⟩
      rintro rfl
      exact ad.co_cycle c ((all a ha').resolve_left ne))
    -- the source of the last update is the update before it, or the start
    have source {w l} (hl : l ∈ fp) (hf : G.rf w l m) : (∀ x ∈ us.getLast?, w = x) ∧ (us = [] → G.IsInit w) ∧ ∃ n, G.wv w = .num n := by
      obtain ⟨hw,-,hin,-⟩ := ad.wf.rf_wf _ _ _ hf
      obtain ⟨before,none⟩ := ad.rmw_source hf (h.act m mA).2.2.1
      have inB : ¬G.IsInit w → w ∈ B.erase m := fun real => by
        have wA := h.only w l hw real hl hin
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact ad.rf_self hf real,down m hm w wA before⟩
      refine ⟨fun x hx => ?_,fun e => ?_,?_⟩
      · obtain ⟨xm,xB⟩ := Finset.mem_erase.mp ((mem x).mp (List.mem_of_getLast? hx))
        have xA := sub xB
        by_contra ne
        refine none x (h.atomic x xA m mA) ⟨?_,(all x xB).resolve_left xm⟩
        by_cases real : G.IsInit w
        · exact ad.wf.co_init w x real (h.act x xA).2.2.1 ⟨l,hin,by rw [Exec.In,(h.act x xA).1]; exact hl⟩ ne
        · exact (last x hx w (inB real)).resolve_left ne
      · by_contra real
        have := (mem w).mpr (inB real)
        rw [e] at this; cases this
      · by_cases real : G.IsInit w
        · exact h.start w l real hl hin
        · exact h.num w (h.only w l hw real hl hin) (nums w (inB real))
    have total {l} (hl : l ∈ fp) : ∃ w, G.rf w l m := ad.wf.rf_total m l (h.act m mA).2.1 (by rw [Exec.In,(h.act m mA).1]; exact hl)
    have um : m ∉ us := fun hu => (Finset.mem_erase.mp ((mem m).mp hu)).1 rfl
    refine ⟨us ++ [m],?_,fun a => ?_,?_,?_,?_,?_⟩
    · exact List.nodup_append.mpr ⟨nd,by simp,fun a ha b hb e => um (by rw [List.mem_singleton] at hb; subst hb; exact e ▸ ha)⟩
    · rw [List.mem_append,mem,List.mem_singleton,Finset.mem_erase]
      by_cases e : a = m <;> simp [e,hm]
    · refine List.isChain_append.mpr ⟨chain,by simp,fun x hx y hy l hl => ?_⟩
      obtain rfl : m = y := by simpa using hy
      rw [Exec.In,(h.act m mA).1] at hl
      obtain ⟨w,hf⟩ := total hl
      exact (source hl hf).1 x hx ▸ hf
    · intro u hu l hl
      cases e : us with
      | nil =>
        rw [e] at hu
        obtain rfl : m = u := by simpa using hu
        obtain ⟨w,hf⟩ := total hl
        exact ⟨w,(source hl hf).2.1 e,hf⟩
      | cons a us' => rw [e] at hu first; exact first u (by simpa using hu) l hl
    · intro u hu a ha
      obtain rfl : m = u := by simpa using hu
      exact all a ha
    · intro a ha
      by_cases e : a = m
      · subst e
        exact number ad (h.act a mA).2.1 fun w l hf => (source (by
          have := (ad.wf.rf_wf _ _ _ hf).2.2.2; rwa [Exec.In,(h.act a mA).1] at this) hf).2.2
      · exact nums a (Finset.mem_erase.mpr ⟨e,ha⟩)

/-- **The updates stand in a line.** -/
theorem chain : ∃ us : List E, us.Nodup ∧ (∀ a, a ∈ us ↔ a ∈ A) ∧ us.IsChain (fun w r => ∀ l, G.In r l → G.rf w l r) ∧
    (∀ u ∈ us.head?, ∀ l ∈ fp, ∃ s, G.IsInit s ∧ G.rf s l u) ∧ ∀ u ∈ us.getLast?, ∀ l ∈ fp, ∀ w, G.In w l → ¬G.co u w := by
  classical
  obtain ⟨us,nd,mem,chain,first,last,-⟩ := h.line ad _ A subset_rfl rfl fun _ _ _ hb _ => hb
  refine ⟨us,nd,mem,chain,first,fun u hu l hl w hw c => ?_⟩
  have uA := (mem u).mp (List.mem_of_getLast? hu)
  have wr := (ad.wf.co_wf _ _ c).2.1
  have ne : w ≠ u := by rintro rfl; exact ad.wf.co_irrefl _ c
  by_cases real : G.IsInit w
  · exact ad.co_cycle c (ad.wf.co_init _ _ real (h.act u uA).2.2.1 ⟨l,hw,by rw [Exec.In,(h.act u uA).1]; exact hl⟩ ne)
  · exact ad.co_cycle c ((last u hu w (h.only w l wr real hl hw)).resolve_left ne)

theorem read_num : ∀ a ∈ A, ∃ n, G.rv a = .num n := by
  classical
  obtain ⟨_,-,-,-,-,-,nums⟩ := h.line ad _ A subset_rfl rfl fun _ _ _ hb _ => hb
  exact nums

end Updates
end Lachesis.Exec
