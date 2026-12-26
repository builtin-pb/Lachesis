import Kernels.TopK.N2
import Kernels.TopK.K7

/-! # The last step, all eight blocks -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem own5_mine {na te : Nat → Nat} {r : Nat} {l : Loc} (hl : Own5 k ρ na te r l) : Mine k ρ l := by
  rcases hl with ⟨i, _, h2, hl⟩ | ⟨i, _, h2, hl⟩ <;> exact outw_mine h hρ h2 l hl
theorem own5_apart {na te : Nat → Nat} {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (hne : r' ≠ r) (l : Loc) (h1 : Own5 k ρ na te r l) (h2 : Own5 k ρ na te r' l) : False := by
  have key (f : Nat → Nat) : pre f r + f r ≤ pre f r' ∨ pre f r' + f r' ≤ pre f r := by
    rw [← pre_succ, ← pre_succ]
    rcases Nat.lt_or_gt_of_ne hne with hh | hh
    · exact .inr (pre_mono hh)
    · exact .inl (pre_mono hh)
  have k1 := key na; have k2 := key te
  have a1 : pre na r + na r ≤ pre na 8 := by rw [← pre_succ]; exact pre_mono hr
  have a2 : pre na r' + na r' ≤ pre na 8 := by rw [← pre_succ]; exact pre_mono hr'
  rcases h1 with ⟨i, hi, g1, h1⟩ | ⟨i, hi, g1, h1⟩ <;> rcases h2 with ⟨j, hj, g2, h2⟩ | ⟨j, hj, g2, h2⟩
  all_goals exact outw_disj h hρ (by omega) (by omega) (by omega) l h1 h2

/-- What a block has written stands in the memories put together. -/
theorem out5_joined {na te : Nat → Nat} {rm s r : Nat} {I J : Nat → Nat} {O : Nat → Loc → Prop} {Ms : Nat → Mem} (htot : pre na 8 ≤ 2047) (ap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O r l → ¬O r' l) (hr : r < 8)
    (hO : ∀ l, Own5 k ρ na te r l → O r l) (h' : Out5 k ρ na te rm s r I J (Ms r)) : Out5 k ρ na te rm s r I J (joined O Ms) := by
  have h8 : pre na r + na r ≤ pre na 8 := by rw [← pre_succ]; exact pre_mono hr
  refine ⟨fun i hi j l hl => joined_eq ap hr (hO l (.inl ⟨i, hi, by omega, List.mem_of_getElem? hl⟩)) (h'.1 i hi j l hl), fun i hi h1 h2 j l hl => joined_eq ap hr (hO l (.inr ⟨i, hi, by omega, List.mem_of_getElem? hl⟩)) (h'.2 i hi h1 h2 j l hl)⟩

/-- **The last step**: `na r` of block `r`'s scores are above the pivot and `te r` at it are sent; every block knows all these counts. -/
theorem end_row {na te : Nat → Nat} {rm F N B n sb : Nat} {s : Nat → Nat} {M : Mem} {Ts Bt : Nat → Nat → Tree} {Md : Nat → Nat → Nat → Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} {I J : Nat → Nat → Nat} (hF : 2 ≤ F) (hrm : rm ≤ 2048) (htot : pre na 8 ≤ 2047) (hte : ∀ j < 8, te j ≤ 2048)
    (hpl : ∀ l, (∃ r < 8, l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0) ∨ Mine k ρ l → (M l).plain) (hc : ∀ r < 8, ∀ j < 8, HoldsV M (blk h hρ r) nmK (4 * j) (na j + 65536 * te j))
    (hI : ∀ r < 8, ∀ i < na r, Holds4 M (blk h hρ r) (148096 + 4 * i) (I r i) ∧ I r i + s r < 2 ^ 32) (hJ : ∀ r < 8, ∀ i < te r, Holds4 M (blk h hρ r) (528 + 4 * i) (J r i) ∧ J r i + s r < 2 ^ 32)
    (won : ∀ M', (∀ r < 8, Out5 k ρ na te rm (s r) r (I r) (J r) M') → Won k d ρ M')
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = br ((AluOp.setp Cmp.ne 32 false).apply [q, 0]) (TopK.pfN (win k (tb h hρ r q)) (v0 k (tb h hρ r q)) (Bt r q)) (Bt r q)) (hB : ∀ r q, ∃ K, Bt r q = .act (.bar sb) K)
    (hBn : ∀ r < 8, ∀ q < 1024, (Bt r q).next [] = .act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + 1056)) fun a => .act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + 1060)) fun a1 =>
      TopK.emN F (obase k (tb h hρ r q)) (s r) (na r) q (win k (tb h hρ r q) + (1280 + (148096 + 4 * q))) ((AluOp.and 32).apply [a.getD 0 0, 65535]) (Md r q (a.getD 0 0) (a1.getD 0 0)) (TopK.tyN F (obase k (tb h hρ r q)) (s r) rm q (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) (te r) ((AluOp.shr 32 false).apply [a.getD 0 0, 16]) (a1.getD 0 0) .done))
    (hMd : ∀ r < 8, ∀ q < 1024, q < na r → ∀ a a1 i, Md r q a a1 i = TopK.tyN F (obase k (tb h hρ r q)) (s r) rm q (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) (te r) ((AluOp.shr 32 false).apply [a, 16]) a1 .done)
    (hW : ∀ r < 8, ∀ q < 1024, Whole (eb h hρ r q) (Rg k (tb h hρ r q)) ((Bt r q).next [])) (hG : ∀ r q a a1 i, GlobD (Md r q a a1 i)) :
    Row h hρ (N + 2) (B + 26) false (n + 1) M Ts := by
  classical
  let O (r : Nat) (l : Loc) : Prop := l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0 ∨ Own5 k ρ na te r l
  have hmh {l : Loc} (hm : Mine k ρ l) {v : String} {c : Nat} {u : Option Nat} {o : Nat} (e : l = .byte v (some (c, u)) o) : False := by obtain ⟨_, _, e'⟩ := mine_heap h hm; rw [e'] at e; cases e
  have hO {r : Nat} {l : Loc} (hl : O r l) : (∃ v o, l = .byte v (some ((blk h hρ r : Nat), none)) o) ∨ Mine k ρ l := by
    rcases hl with hl | hl | hl
    · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact .inl ⟨_, _, rfl⟩
    · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact .inl ⟨_, _, rfl⟩
    · exact .inr (own5_mine h hρ hl)
  have ap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O r l → ¬O r' l := fun r hr r' hr' hne l h1 h2 => by
    rcases hO h1 with ⟨_, _, e1⟩ | m1 <;> rcases hO h2 with ⟨_, _, e2⟩ | m2
    · rw [e1] at e2; simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e2; exact hne (blk_inj h hρ hr' hr e2.2.1.1.symm)
    · exact hmh m2 e1
    · exact hmh m1 e2
    · have own {r : Nat} (hl : O r l) : Own5 k ρ na te r l := by
        rcases hl with hl | hl | hl
        · obtain ⟨_, _, e⟩ := wv_mem.1 hl; exact (hmh m1 e).elim
        · obtain ⟨_, _, e⟩ := wv_mem.1 hl; exact (hmh m1 e).elim
        · exact hl
      exact own5_apart h hρ hr hr' hne l (own h1) (own h2)
  refine ⟨fun r l => Shr (blk h hρ r) l ∨ Mine k ρ l, O, fun _ => G, fun _ _ => [], false, fun r M' Ts' => (∀ q < 1024, Ts' q = .done) ∧ Out5 k ρ na te rm (s r) r (I r) (J r) M', ⟨_, hst, .inl fun _ _ _ h => h⟩, .inr fun r _ l hl => ?_, fun r hr => ?_, ap, fun Ms Ts' hF => .inl ⟨rfl, fun r hr => (hF r hr).1, _, joined_ok O Ms M, won _ fun r hr => out5_joined h hρ htot ap hr (fun _ hl => .inr (.inr hl)) (hF r hr).2⟩⟩
  · intro v c' u o e
    rcases hO hl with ⟨_, _, e'⟩ | hm
    · rw [e'] at e; exact (Prod.mk.inj (Option.some.inj (Loc.byte.inj e).2.1)).1.symm
    · exact (hmh hm e).elim
  · refine Cta.ending h hρ (I := I r) (J := J r) (Bt := Bt r) (Md := Md r) (sb := sb) (s := s r) hF hr hrm htot hte (hc r hr) (hI r hr) (hJ r hr) (fun l hl => hpl l ?_) (fun _ h => by cases h) (fun _ h => by cases h) (fun l hl => hl) (fun l hl => ?_) (hT r hr) (hB r) (hBn r hr) (hMd r hr) (hW r hr) (hG r)
    · rcases hl with hl | hl | hl
      · exact .inl ⟨r, hr, .inl hl⟩
      · exact .inl ⟨r, hr, .inr hl⟩
      · exact .inr (own5_mine h hρ hl)
    · have hs : ∃ v o, l = .byte v (some ((blk h hρ r : Nat), none)) o := by
        rcases hl with ⟨_, _, hl⟩ | ⟨_, _, hl⟩
        · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact ⟨_, _, rfl⟩
        · obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact ⟨_, _, rfl⟩
      obtain ⟨v, o, rfl⟩ := hs
      refine ⟨aw_shr h hρ ⟨_, _, _, rfl⟩, fun r' hr' hne hl' => ?_, .inr fun v' c' u' o' e => ?_⟩
      · rcases hl' with ⟨_, _, _, e⟩ | hm
        · exact hne (blk_inj h hρ hr' hr (Prod.mk.inj (Option.some.inj (Loc.byte.inj e).2.1)).1.symm)
        · exact hmh hm (v := v) (c := (blk h hρ r : Nat)) (u := none) (o := o) (Eq.refl _)
      · exact (Prod.mk.inj (Option.some.inj (Loc.byte.inj e).2.1)).1.symm
end
end Lachesis.TopK
#print axioms Lachesis.TopK.end_row
