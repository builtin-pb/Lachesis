import Kernels.MegaMoeEightGpus.Told13
import Kernels.MegaMoeEightGpus.UseF
import Kernels.MegaMoeEightGpus.BetweenKnown
import Kernels.MegaMoeEightGpus.TotalDef

/-! # Whoever stores into the counts and the slots of the ranks is one of the lines named there: for a launch, and for a run -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem store_lines : (siteL.all fun x => (Nat.ble x.2.2.2 17152 || Nat.ble 20224 x.2.2.1 || [355, 392, 429].any (Nat.beq x.1) || Nat.beq x.1 1041 && Nat.beq x.2.1 1) &&
    (Nat.ble x.2.2.2 21140224 || Nat.ble 47682304 x.2.2.1 || Nat.beq x.1 480 || (rowLs.map (·.1)).any (Nat.beq x.1) && Nat.beq x.2.1 1)) = true := by decide +kernel
theorem count_l1041 : line 1041 = (none, .st .weak (.sp .global) 8 (.disp 774 64 17152) [.imm 0]) := by rfl

namespace World
/-- **Which lines store** at a count (`o` below 20,224) or a slot: the puts', in any rank's buffer; the clears', in the rank's own. -/
theorem post_line {x : W.E} {q o : Nat} (hm : W.Mine x) (hw : W.H.Writes x) (hq : q < 8) (hl : W.H.In x (bufOf q o)) (ho : 17152 ≤ o ∧ o < 20224 ∨ 21140224 ≤ o ∧ o < 47682304) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev x = .own t (t, i) j (.acc b) ∧
      (o < 20224 ∧ ((∃ z ∈ turns3, W.pc t i = z.pu) ∨ W.pc t i = 1041 ∧ q = k.r) ∨ 21140224 ≤ o ∧ (W.pc t i = 480 ∨ W.pc t i ∈ rowLs.map (·.1) ∧ q = k.r)) := by
  rcases put_site hm hw hq hl with ⟨t, i, j, a, L, x, hx, h1, h0, h2, h3⟩ | ⟨-, -, h⟩
  · refine ⟨t, i, j, _, L.ev, ?_⟩
    have key := List.all_eq_true.1 store_lines x hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, beq_dec, decide_eq_true_eq, List.any_eq_true, h1] at key
    obtain ⟨g1, g2⟩ := key
    rcases ho with ho | ho
    · refine .inl ⟨ho.2, ?_⟩
      rcases g1 with ((g | g) | ⟨p, hp, g⟩) | g
      · omega
      · omega
      · left
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        exacts [⟨_, .head _, g⟩, ⟨_, .tail _ (.head _), g⟩, ⟨_, .tail _ (.tail _ (.head _)), g⟩]
      · exact .inr ⟨g.1, h0 g.2⟩
    · refine .inr ⟨ho.1, ?_⟩
      rcases g2 with ((g | g) | g) | ⟨⟨p, hp, g⟩, g'⟩
      · omega
      · omega
      · exact .inl g
      · exact .inr ⟨g ▸ hp, h0 g'⟩
  · omega

/-- What line 1041 stores: 0, at one whole count of its own rank. -/
theorem count_zero {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {x : W.E} (h : W.H.ev x = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 1041) : ∃ l < 384, W.H.fp x = wordAt k.r (17152 + 8 * l) 8 ∧ W.H.wv x = .num 0 := by
  have hi := ev_len h
  have hp := past_of h
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl : line (W.st t i).pc = _ := (congrArg line hpc).trans count_l1041
  have hv := valid_of_ev h (by simp) (List.getElem?_eq_getElem hi)
  obtain ⟨told, pick, hv⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨v, ha, -⟩ := hv
  obtain ⟨-, l, hl', rfl⟩ := count_at1041 hi hp hpc (y := (.disp 774 64 17152, 8)) (by rw [hpc, count_l1041]; exact .head _) ha
  have hb := (W.set.buf_low W.set.gpu).1
  have R := N.rec_st1 (y := 0) hl ha (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) rfl
  obtain ⟨rfl, hy⟩ := rec_one h (List.getElem?_eq_getElem hi) (by rw [R])
  cases hy
  exact ⟨l, hl', fp_word W.set.gpu h, by simp [Exec.wv, Exec.acc?, h]⟩

section
variable (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W)
include U B Kn

/-- **Who stores at a count** (`Posted.sites`): the rank `q` that sends, its number; or the rank `d` itself, 0 at the whole word (1041). -/
theorem count_site {x : W.E} {d q : Fin 8} {e : Fin 48} {b : Nat} (hm : W.Mine x) (hw : W.H.Writes x) (hb : b < 8) (hl : W.H.In x (bufOf d (At.count e q + b))) :
    q = W.me ∧ (W.X.letters (Run.counts C)).put (d, e, q) k.j x ∨ d = W.me ∧ W.H.fp x = wordAt d (At.count e q) 8 ∧ W.H.wv x = .num 0 ∧ ∃ (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev x = .own t (t, i) j y ∧ W.pc t i = 1041 := by
  have he := e.isLt; have hq := q.isLt
  have hc : At.count e q = 17152 + 64 * e + 8 * q := rfl
  obtain ⟨t, i, j, y, h1, ⟨-, ⟨z, hz, h2⟩ | ⟨h2, h3⟩⟩ | ⟨h, -⟩⟩ := post_line hm hw d.isLt hl (by omega)
  · left
    have P := count_put_at U B Kn hz h1 h2
    obtain ⟨-, v, -, -, -, -, -, -, h4⟩ := id P
    unfold Exec.In at hl
    rw [h4] at hl
    obtain ⟨b', hb', h5⟩ := mem_word.1 hl
    obtain ⟨h6, h7⟩ := Front.Loc.heap.inj (Prod.mk.inj h5).2
    obtain ⟨h8, h9⟩ := count_inj h7 hb hb' hq W.set.gpu
    obtain rfl : d = _ := Fin.ext h6
    obtain rfl : e = _ := Fin.ext h8
    obtain rfl : q = W.me := Fin.ext h9
    exact ⟨rfl, P⟩
  · right
    obtain ⟨l, hl', h4, h5⟩ := count_zero h1 h2
    unfold Exec.In at hl
    rw [h4] at hl
    obtain ⟨b', hb', h6⟩ := mem_word.1 hl
    have h7 := (Front.Loc.heap.inj (Prod.mk.inj h6).2).2
    refine ⟨Fin.ext h3, ?_, h5, t, i, j, .acc y, h1, h2⟩
    rw [h4, h3, show At.count e q = 17152 + 8 * l by omega]
  · omega

/-- **Who stores at a slot** (`Posted.sites`): the rank `q` that sends; or one of the clears of rank `d` itself. -/
theorem slot_site_ {x : W.E} {d q : Fin 8} {e : Fin 48} {s : Fin 17280} {b : Nat} (hm : W.Mine x) (hw : W.H.Writes x) (hb : b < 4) (hl : W.H.In x (bufOf d (At.slot e q s + b))) :
    q = W.me ∧ (W.X.letters (Run.slots C)).put (d, e, q, s) k.j x ∨ d = W.me ∧ ∃ (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev x = .own t (t, i) j y ∧ W.pc t i ∈ rowLs.map (·.1) := by
  have he := e.isLt; have hq := q.isLt; have hs := s.isLt
  have hc : At.slot e q s = 21140224 + 4 * (138240 * e + 17280 * q + s) := rfl
  obtain ⟨t, i, j, y, h1, ⟨h, -⟩ | ⟨-, h2 | ⟨h2, h3⟩⟩⟩ := post_line hm hw d.isLt hl (by omega)
  · omega
  · left
    obtain ⟨s', -, P⟩ := slot_put_at U B Kn h1 h2
    obtain ⟨-, v, -, -, -, -, -, -, h4⟩ := id P
    unfold Exec.In at hl
    rw [h4] at hl
    obtain ⟨b', hb', h5⟩ := mem_word.1 hl
    obtain ⟨h6, h7⟩ := Front.Loc.heap.inj (Prod.mk.inj h5).2
    obtain ⟨h8, h9, h10⟩ := slot_inj h7 hb hb' hs s'.isLt hq W.set.gpu
    obtain rfl : d = _ := Fin.ext h6
    obtain rfl : e = _ := Fin.ext h8
    obtain rfl : q = W.me := Fin.ext h9
    obtain rfl : s = s' := Fin.ext h10
    exact ⟨rfl, P⟩
  · exact .inr ⟨Fin.ext h3, t, i, j, .acc y, h1, h2⟩
end
end World

namespace Run
variable {S : Launches} {X : Run S C}
/-- A store outside the writers' region is a rank's kernel's, in its world. -/
theorem in_world (U : X.Each Uses) {x : X.E} {q o : Nat} (hi : ¬X.H.IsInit x) (hw : X.H.Writes x) (hl : X.H.In x (bufOf q o)) (ho : ¬(At.token ≤ o ∧ o < At.sharedInner)) :
    ∃ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), (X.at (k := ⟨S, κ⟩) h).Mine x := by
  obtain ⟨n, hn⟩ := X.of_some hi
  obtain ⟨-, -, j, r, rfl | rfl⟩ := of_cases hn
  · exact absurd (writer_region r.isLt hn hw hl).2 ho
  · obtain ⟨κ, hκ⟩ := hn.fin
    exact ⟨κ, X.ksetup hκ r.isLt, (mine_iff (h := X.ksetup hκ r.isLt)).2 (hκ ▸ hn)⟩

/-- **A count stored for a rank, in any call, is of rows that there may be.** -/
theorem counted_ (U : X.Each Uses) (B : X.Each Begins) : MegaMoeEightGpus.Counted X := fun {x d e q b} hd he hq hb hw hi hl => by
  obtain ⟨κ, hs, hm⟩ := in_world U hi hw hl (by unfold At.token At.sharedInner At.count; omega)
  have b0 : Begun (X.at (k := ⟨S, κ⟩) hs) := ⟨x, hm⟩
  rcases count_site (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b0) (experts U) (d := ⟨d, hd⟩) (e := ⟨e, he⟩) (q := ⟨q, hq⟩) hm hw hb hl with ⟨h1, -, v, h2, t, r, j, fp, h3, h4⟩ | ⟨-, h1, h2, -⟩
  · have h3 : X.H.ev x = _ := h3
    refine ⟨h4, v, by simp [Exec.wv, Exec.acc?, h3], ?_⟩
    have h2 : v = 2 ^ 32 + C.sent (⟨S, κ⟩ : Job).j q d e := h2
    have h5 : q = (⟨S, κ⟩ : Job).r := congrArg Fin.val h1
    have := sent_low (X.at (k := ⟨S, κ⟩) hs) (d := d) (e := e)
    rw [h2, h5]; omega
  · exact ⟨h1, 0, h2, by decide⟩
end Run
end Lachesis.MegaMoeEightGpus
