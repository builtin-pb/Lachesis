import Kernels.MoeGemmSecond.Products

/-! # The rules for products and commits -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

/-- What a product's descriptor is, from the numbers in its registers. -/
theorem prod_of {dd aa bb ii en sa sb : Src Reg} {s : State} {i u a st A B I e : Nat} (hd : s.val (env k d t) dd = some (128 * a)) (hA : s.val (env k d t) aa = some A) (hB : s.val (env k d t) bb = some B) (hI : s.val (env k d t) ii = some I) (he : s.val (env k d t) en = some e)
    (hsa : s.val (env k d t) sa = some 260) (hsb : s.val (env k d t) sb = some 256) (eA : A = (4672 + 1024 * st + 2 * i) + 2 ^ 32 * hiDesc) (eB : B = (576 + 512 * st + 2 * i) + 2 ^ 32 * hiDesc) (hu : u < 4) (eI : I = iDesc u) (ha : a < 2) :
    (env k d t).mmaOf s .mxf8f6f4 dd 0 aa none bb ii [] (some ((sa, 0), sb, 0)) en = some (prodOf st i u a (e != 0)) := by
  have t0 (y : Nat) (hy : y < 2 ^ 32) : tmemAt y 0 0 = y := by unfold tmemAt; omega
  subst eI eA eB
  simp only [Env.mmaOf, hd, hA, hB, hI, he, hsa, hsb, scaled_eq u hu, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.mapM_nil, t0 _ (show 128 * a < 2 ^ 32 by omega), t0 260 (by decide), t0 256 (by decide)]
  rfl

theorem scaleA_ne (c : Nat) : scaleA c ≠ [] := by unfold scaleA; exact List.ne_nil_of_mem (List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩)
theorem scaleB_ne (c : Nat) : scaleB c ≠ [] := by unfold scaleB; exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨0, List.mem_range.2 (by decide), List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩⟩)

theorem zip_mem {α β : Type} {xs : List α} {vs : List β} {x : α} (hx : x ∈ xs) (hl : vs.length = xs.length) : ∃ v, (x, v) ∈ xs.zip vs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨vs[i], List.mem_iff_getElem.2 ⟨i, by simp [hl, hi], by simp⟩⟩

theorem unit_of {L c' s a : Nat} {acc : Bool} {A B0 B1 : Fp} {vs : List Val} {n : Nat} (hc : c' = L ∨ c' = L + 1) (hA : A ≠ [] ∧ ∀ l ∈ A, ∃ o, l = sm c' o ∧ wtAt s ≤ o ∧ o < wtAt s + 16384)
    (hB0 : B0 ≠ [] ∧ ∀ l ∈ B0, ∃ o, l = sm L o ∧ tokAt s ≤ o ∧ o < tokAt s + 8192) (hB1 : B1 ≠ [] ∧ ∀ l ∈ B1, ∃ o, l = sm (L + 1) o ∧ tokAt s ≤ o ∧ o < tokAt s + 8192)
    (hl : vs.length = (readList A B0 B1 c' a acc).length) :
    MmaUnit L c' s a acc (((readList A B0 B1 c' a acc).zip vs).map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access Loc Nat .unit)) ++ [⟨accFp c' a, .write .weak n⟩]) := by
  have nA := scaleA_ne c'
  have nB := scaleB_ne c'
  refine ⟨_, _, _, rfl, acc_ne _ _, fun l => mem_acc, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨⟨fp, op⟩, v⟩, hz, rfl⟩ := List.mem_map.1 hx
    have hm := (List.of_mem_zip hz).1
    unfold readList at hm
    refine ⟨op, v, rfl, ?_⟩
    dsimp only
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hA.1, .inl ⟨rfl, c', hc, fun l hl => let ⟨o, h1, h2⟩ := hA.2 l hl; ⟨o, h1, .inr h2⟩⟩⟩
    · exact ⟨hB0.1, .inl ⟨rfl, L, .inl rfl, fun l hl => let ⟨o, h1, h2⟩ := hB0.2 l hl; ⟨o, h1, .inl h2⟩⟩⟩
    · exact ⟨hB1.1, .inl ⟨rfl, L + 1, .inr rfl, fun l hl => let ⟨o, h1, h2⟩ := hB1.2 l hl; ⟨o, h1, .inl h2⟩⟩⟩
    · cases acc with
      | false => simp at hm
      | true =>
        simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨acc_ne _ _, .inr (.inl ⟨rfl, rfl, fun _ => Iff.rfl⟩)⟩
    · exact ⟨nA, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
    · exact ⟨nB, .inr (.inr ⟨rfl, .inr rfl⟩)⟩
  · obtain ⟨v, hv⟩ := zip_mem (x := (scaleA c', AsyncOperand.tmem)) (by simp [readList]) hl
    exact ⟨v, List.mem_map.2 ⟨_, hv, rfl⟩⟩
  · obtain ⟨v, hv⟩ := zip_mem (x := (scaleB c', AsyncOperand.tmem)) (by simp [readList]) hl
    exact ⟨v, List.mem_map.2 ⟨_, hv, rfl⟩⟩

theorem Go.mma (h : Setup k d) {ph q mm i u a a' st s' A B I e : Nat} {acc : Bool} {dd aa bb ii en sa sb : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .mma .mxf8f6f4 dd 0 aa none bb ii [] (some ((sa, 0), sb, 0)) en)) (hm : mm = m)
    (hd : opd (win t) b dd = some (128 * a)) (hA : opd (win t) b aa = some A) (hB : opd (win t) b bb = some B) (hI : opd (win t) b ii = some I) (he : opd (win t) b en = some e)
    (hsa : opd (win t) b sa = some 260) (hsb : opd (win t) b sb = some 256) (eA : A = (4672 + 1024 * st + 2 * i) + 2 ^ 32 * hiDesc) (eB : B = (576 + 512 * st + 2 * i) + 2 ^ 32 * hiDesc) (hs : st < 8 ∧ i < 4 ∧ u < 4 ∧ a < 2) (eI : I = iDesc u)
    (e1 : s' = st) (e2 : a' = a) (e3 : acc = (e != 0)) {q' : Nat} (e4 : i = q' % 4 ∧ u = q' / 4 % 4) (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .mma s' a' acc q'⟩ :: F) := by
  subst e1 e2 e3
  obtain ⟨rfl, rfl⟩ := e4
  obtain ⟨hst, hi, hu, ha⟩ := hs
  obtain ⟨s0, s1, hss, hsh, htm⟩ := sides_eq (t := t) h
  have e8 : ld (t.1.val) = ld t.1 := rfl
  have g0 : ∀ o < 213820, s0.sh (adr t.1 o) = some (.cluster, adr (MoeGemmSecond.ld t.1) o) := fun o ho => (hsh t.1 rfl o ho).1
  have g1 : ∀ o < 213820, s1.sh (adr t.1 o) = some (.cluster, adr (MoeGemmSecond.ld t.1 + 1) o) := fun o ho => (hsh t.1 rfl o ho).2
  have t0 : ∀ r q, s0.tm (.cell t.1 r q) = some (.cell (MoeGemmSecond.ld t.1) r q) := fun r q => (htm r q).1
  have t1 : ∀ r q, s1.tm (.cell t.1 r q) = some (.cell (MoeGemmSecond.ld t.1 + 1) r q) := fun r q => (htm r q).2
  obtain ⟨A0, B0, B1, hR0, ⟨p0, p1, p2⟩, a0, b0, b1⟩ := prod_reads (d := d) h g0 g1 (j := 0) rfl (by unfold MoeGemmSecond.ld; omega) g0 t0 hst hi (u := q' / 4 % 4) ha (e != 0)
  obtain ⟨A1, C0, C1, hR1, ⟨q0, q1, q2⟩, a1, c0, c1⟩ := prod_reads (d := d) h g0 g1 (j := 1) rfl (by unfold MoeGemmSecond.ld; omega) g1 t1 hst hi (u := q' / 4 % 4) ha (e != 0)
  have harch : (env k d t).arch = Env.b300 := h.host.arch
  have key (s : State) (hs : At s pc m cl b) := mma_step (prod_of (k := k) (d := d) (t := t) (hs.kn.opd (h.text t) hd) (hs.kn.opd (h.text t) hA) (hs.kn.opd (h.text t) hB) (hs.kn.opd (h.text t) hI) (hs.kn.opd (h.text t) he) (hs.kn.opd (h.text t) hsa) (hs.kn.opd (h.text t) hsb) eA eB hu eI ha) hss
    (prod_ok _ hst _ hi _ hu _ ha _) (by rw [harch]; exact prod_arith ..) hR0 hR1 (prod_cells t0 ha _ 0) (prod_cells t1 ha _ 1) (acc_ne _ _) (acc_ne _ _)
  refine .one h hp hc hm rfl (fun s hs => let ⟨_, _, _, _, _, _, _, _, _, _, e⟩ := key s hs .all .all; ⟨_, _, _, _, e⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  obtain ⟨f, vs0, ws0, vs1, ws1, hf, l0, l1, v0, v1, e⟩ := key s hs told pick
  cases e.symm.trans hr
  rw [harch] at hf
  exact ⟨.mma (unit_of (.inl rfl) a0 b0 b1 l0) (unit_of (.inr rfl) a1 c0 c1 l1) ⟨_, _, _, _, _, f, hf, rfl, l0, v0.1, v0.2, p0, p1, p2⟩ ⟨_, _, _, _, _, f, hf, rfl, l1, v1.1, v1.2, q0, q1, q2⟩, _, hs.next, cont⟩

theorem Go.commit (h : Setup k d) {ph q mm o o' : Nat} {a cm : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .commit a (some cm))) (hm : mm = m) (ha : opd (win t) b a = some (adr t.1 o)) (h3 : opd (win t) b cm = some 3)
    (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o) (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .commit o'⟩ :: F) := by
  subst e
  have w (r : Nat) (hr : r < 2) : (env k d t).mapa (adr t.1 o') r = some (adr (MoeGemmSecond.ld t.1 + r) o') := by
    rw [adr_own, h.mapa t (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show o' < 213820 by have : smBytes = 213820 := rfl; omega) 1024) (by decide)) hr, adr_own, show (MoeGemmSecond.ld t.1 + r) % 2 = r by unfold MoeGemmSecond.ld; omega]
  have key (s : State) (hs : At s pc m cl b) := commit_step (hs.kn.opd (h.text t) ha) (hs.kn.opd (h.text t) h3) (by rw [h.both t rfl (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl) (w 0 Nat.two_pos) (w 1 Nat.one_lt_two)
    (eightB h t (by unfold MoeGemmSecond.ld; omega) ho.1 ho.2) (eightB h t (by unfold MoeGemmSecond.ld; omega) ho.1 ho.2)
  refine .one h hp hc hm rfl (fun s hs => ⟨_, _, _, _, key s hs .all .all⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  cases (key s hs told pick).symm.trans hr
  exact ⟨.commit, _, hs.next, cont⟩

end
end Lachesis.MoeGemmSecond
