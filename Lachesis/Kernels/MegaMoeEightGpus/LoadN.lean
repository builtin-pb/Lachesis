import Kernels.MegaMoeEightGpus.LoadM
import Kernels.MegaMoeEightGpus.PlacesA
import Kernels.MegaMoeEightGpus.BetweenFetch
import Kernels.MegaMoeEightGpus.OwnEarly
import Kernels.MegaMoeEightGpus.EpiF

/-! # What the loaders bring is a number

A copy into a stage reads the rank's tokens, the pool, the numbers between the products, or a matrix. What was written there, in whatever call, is a plain store's number, or was copied out of the places for rows and out of the epilogue's rows, which hold numbers in their first use. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Four lines copy into global memory; -/
theorem copies_out : ((List.range len).all fun p => match line p with | (_, .cpBulk dw ..) => !glob dw || (757 :: Epi.rowCp).any (Nat.beq p) | _ => true) = true := by decide +kernel
/-- and whatever else writes where the loaders read is a store. -/
theorem pool_st : (siteL.all fun x => Nat.ble x.2.2.2 325393152 || stI (line x.1).2 && (line x.1).1.isNone) = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **What is read of the rows' places for a copy out of them** is numbers. -/
theorem copy_src (TA : ToldAll W) (Fe : Fetched W) {q i1 : W.E} {ls : List Loc} {v : Val} (hq : W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) v⟩) (hls : ∀ l ∈ ls, ∃ c o, l = sm k c o ∧ 1536 ≤ o ∧ o < 47104) : ∃ n, W.H.rv q = .num n := by
  have hrd : W.H.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have hnw : ¬W.H.Writes q := by simp [Exec.Writes, Exec.acc?, hq, Op.writes]
  have hqi := unit_new hq
  refine (W.ha.wf.rv_wf q hrd).number fun w l hrf => ?_
  obtain ⟨hw, -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨c, o, rfl, o1, o2⟩ : ∃ c o, l = sm k c o ∧ 1536 ≤ o ∧ o < 47104 := by
    unfold Exec.In at hl2
    rw [fp_unit_lone hq fun l hl => by obtain ⟨c, o, rfl, -⟩ := hls l hl; infer_instance] at hl2
    exact hls l hl2
  by_cases hi : W.H.IsInit w
  · exact init_sm hi hl1
  suffices ∃ n, W.H.wv w = .num n by obtain ⟨n, h⟩ := this; rw [h]; rfl
  have old : ∀ {x : W.E}, ¬W.H.IsInit x → W.H.IsMemOp x → W.H.In x (sm k c o) → Old W x ∨ ∃ wr t i n, LateUse W c o wr x t i n := fun {x} hx hm hl => by
    obtain ⟨u, j, hof⟩ := of_any hx ⟨_, _, hl⟩
    by_cases h0 : cnt (W.st u) 5803 j = 0
    · exact .inl ⟨u, j, hof, h0⟩
    · obtain ⟨wr, n, L⟩ := late_use TA Fe hof h0 hm hl (by omega); exact .inr ⟨wr, u, j, n, L⟩
  have H : FirstUse W c o := by
    by_cases h : o < 30720
    · exact row_early TA Fe o1 h
    · exact epi_early TA (by omega) o2
  have oq : Old W q := (old hqi (.inl hrd) hl2).resolve_right fun ⟨wr, t, i, n, L⟩ => by
    have h := L.how
    obtain rfl := L.writes.2.1 hrd
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨-, -, fp, v, h, -⟩ := h
    rw [hq] at h; cases h
  rcases old hi (.inr hw) hl1 with ow | ⟨wr, t, i, n, L⟩
  · by_cases h : o < 30720
    · obtain ⟨wr, e0, t, i, b, U⟩ := row_use TA Fe ow (.inr hw) hl1 o1 h
      obtain rfl := U.writes.1.1 hw
      have h := U.how
      simp only [ite_true] at h
      obtain ⟨-, -, r, h, n, hn⟩ := h
      exact ⟨n, by simp only [Exec.wv, U.mem.ev, Exec.acc?, h]; exact hn⟩
    · obtain ⟨t, i, h3, h4⟩ := ow
      obtain ⟨t, i, p, kd, r, a, U⟩ := Epi.use_of TA hl1 (of_not_init h3) (.inr hw) (.inl ⟨by omega, o2⟩) (.inl fun t' i' h5 => by obtain ⟨rfl, rfl⟩ := Epi.of_one h3 h5; exact h4)
      exact U.data.2.1 hw
  · exact (W.ha.not_cause_rf hrf (old_late H oq (.inl hrd) hl2 L (by rintro rfl; exact hnw hw))).elim

/-- **A copy into global memory writes numbers.** -/
theorem copy_num (TA : ToldAll W) (Fe : Fetched W) {w : W.E} {m o : Nat} {t : Thread k} {i : Nat} (L : Copies W w m o t i) (hw : W.H.Writes w) : ∃ n, W.H.wv w = .num n := by
  obtain ⟨i0, b, x, hev, h0⟩ := L.ev
  have hi := L.lt
  have hp := L.past
  have hpc : W.pc t i ∈ 757 :: Epi.rowCp := by
    obtain ⟨dw, sw, dst, src, sz, mb, hl, vd, vs, -, -, h⟩ := L.at_
    have hd : glob dw = true := by
      rcases h with ⟨-, h, -⟩ | ⟨M, ps, -, -, ⟨-, h, -⟩ | ⟨h, -⟩⟩
      · exact absurd hw h
      · exact h
      · exact absurd hw h
    have h1 := List.all_eq_true.1 copies_out _ (List.mem_range.2 (W.nx (List.getElem?_eq_getElem hi)).lt)
    rw [show (W.st t i).pc = W.pc t i from rfl, hl] at h1
    simp only [hd, Bool.not_true, Bool.false_or] at h1
    obtain ⟨p, h2, h3⟩ := List.any_eq_true.1 h1
    rw [Nat.beq_eq] at h3; exact h3 ▸ h2
  have out : ∀ {q i1 : W.E} {ls ld : List Loc} {v : Val}, b = ⟨ld, .copy q⟩ → W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) v⟩ → (∀ l ∈ ls, ∃ c o, l = sm k c o ∧ 1536 ≤ o ∧ o < 47104) → ∃ n, W.H.wv w = .num n := fun {q i1 ls ld v} hb hq hls => by
    obtain ⟨n, hn⟩ := copy_src TA Fe hq hls
    exact ⟨n, by subst hb; simp only [Exec.wv, hev, Exec.acc?]; exact hn⟩
  have rd : ∀ {ls : List Loc} {v : Val}, b ≠ ⟨ls, .read .weak (.feed .src) v⟩ := fun h => by subst h; simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw
  rcases List.mem_cons.1 hpc with h | h
  · have hwp := pull_warp hi hp (by omega)
    obtain ⟨-, rfl, -, ls, r, w', u0, c1, c2, c3, -, c4⟩ := out_events TA h h0
    rcases c4 hev with rfl | rfl
    · rw [hev] at c1; cases c1; exact (rd rfl).elim
    · rw [hev] at c2; cases c2
      exact out rfl c1 fun l hl => by obtain ⟨o, h, h1, h2⟩ := c3 l hl; exact ⟨_, o, h, by unfold rowAt at h1; omega, by unfold rowAt at h2; omega⟩
  · have hr := List.getElem?_eq_getElem hi
    obtain ⟨r, hr2, hu⟩ := Epi.cp_use _ h
    obtain ⟨ls, ld, v, hrc, hls, -⟩ := Epi.cp_rec hr hp (valid_ev TA h0) hu rfl
    rcases Epi.copy_two hev h0 hr (by rw [hrc]) with h | ⟨q, i1, h, hq⟩
    · exact (rd h).elim
    · have := W.wp_lt t
      exact out h hq fun l hl => by obtain ⟨o, h, h1, h2⟩ := hls l hl; exact ⟨_, o, h, by omega, by omega⟩

/-- A place of global memory where a loader's copy may read: of a buffer, the tokens and their scales, the pool, or the numbers between the products; or of a tensor. -/
def Loads (m o : Nat) : Prop := m < 8 ∧ (At.token ≤ o ∧ o < At.sharedInner ∨ 325393152 ≤ o ∧ o < At.size) ∨ 8 ≤ m

/-- **Whatever a kernel writes there is a number.** -/
theorem loads_num (S : Sums W) (TA : ToldAll W) (Fe : Fetched W) {w : W.E} {m o : Nat} (hM : W.Mine w) (hw : W.H.Writes w) (hl : W.H.In w (none, .heap m o)) (h : Loads m o) : ∃ n, W.H.wv w = .num n := by
  rcases h with ⟨h8, h⟩ | h8
  · rcases put_site hM hw h8 hl with ⟨t, i, j, a, L, x, hx, h1, -, h2, h3⟩ | ⟨⟨t, i, L⟩, -⟩
    · rcases h with h | h
      · exact absurd h (World.stores hM hw h8 hl).2
      have h4 := List.all_eq_true.1 pool_st x hx
      rw [Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h4
      exact (st_write L (by rw [← h1]; exact h4.resolve_left (by omega))).1
    · exact copy_num TA Fe L hw
  · rcases touches tails TA hM (.inr hw) hl with ⟨_, _, _, _, _, h, _, _⟩ | ⟨t, i, j, a, L, _, h⟩ | ⟨t, i, _, b, _, ev, _, _, _, _, ⟨v, hv⟩, _⟩ | ⟨_, _, _, _, hm, _⟩
    · omega
    · exact (st_write L (List.all_eq_true.1 result_st.2 _ h)).1
    · simp [Exec.Writes, Exec.acc?, ev, hv, Op.writes] at hw
    · have := W.set.gpu; omega
end World

/-- **What is written in any call where a loader may read is a number**, or it is there from the start. -/
theorem Run.loads_fed {S : Launches} {X : Run S C} (T : X.Each Sums) (N : MegaMoeEightGpus.Counted X) {w : X.E} {m o : Nat} (hw : X.H.Writes w) (hl : X.H.In w (none, .heap m o)) (h : World.Loads m o) : (X.H.wv w).obj = false := by
  have U : X.Each Uses := fun _ _ _ => World.uses
  by_cases iw : X.H.IsInit w
  · obtain ⟨l', v, ev⟩ := iw
    have : l' = (none, .heap m o) := by simpa [Exec.In, Exec.fp, ev, eq_comm] using hl
    subst this
    simp only [Exec.wv, ev]
    rw [X.init_ev ev]
    show (match S.init m o with | some n => Val.num n.val | none => .leftover).obj = false
    split <;> rfl
  suffices ∃ n, X.H.wv w = .num n by obtain ⟨n, h⟩ := this; rw [h]; rfl
  obtain ⟨n, hn⟩ := Run.of_some iw
  obtain ⟨κ, hκ, j, r, rfl | rfl⟩ := Run.of_cases hn
  · obtain ⟨g, -, -, -, h1, -⟩ := Run.writer_use r.isLt hn (.inr hw)
    exact g.2.2 hw fun hr => ((h1 hw).1 hr).elim
  · have h' := X.ksetup hκ r.isLt
    have me := (Run.mine_iff (h := h')).2 (hκ ▸ hn)
    have S' := T κ h' ⟨w, me⟩
    have TA := World.told_all (W := X.at (k := ⟨S, κ⟩) h') S' N
    exact World.loads_num (W := X.at (k := ⟨S, κ⟩) h') S' TA (fun _ re _ _ hl => Run.fetched (X := X) U re hl) me hw hl h

/-- **What a loader's copy brings is a number**, in every run in which the kernels' threads read the sums right. -/
theorem brought_all (T : W.X.Each Sums) (N : MegaMoeEightGpus.Counted W.X) (S : Sums W) : MegaMoeEightGpus.FedNums W := fun {c j g e i0 q t i b} F hop => by
  have TA := World.told_all S N
  -- the copy's own reading
  have hi := ev_lt F.issue
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨ls, ld, lf, u0, u1, k9, k2, -⟩ := World.put_rec S F.line hi (past_of F.issue) hr (valid_ev TA F.issue) F.step
  obtain ⟨name, hinj, h2⟩ := W.named
  obtain ⟨t', n, u', j', rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 F.ev
  obtain ⟨rfl, rfl⟩ : t' = k.th t ∧ n = i := by
    obtain ⟨a, c', h11, h12, -⟩ := Prog.own_name h2 F.issue
    rw [h12] at h6; cases h6; cases h11; exact ⟨rfl, rfl⟩
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  obtain ⟨-, h11⟩ := Access.mk.inj h7
  rw [hop] at h11
  obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
  rw [k9] at h8
  obtain ⟨rfl, hun⟩ : u' = 0 ∧ un = [⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩, .signal (mb k t.1 (229472 + 8 * (g % 6))) (.mb 0 (-(W.bytesOf t.1 g j : Int))) u1] ++ (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]) := by
    match u', h8 with
    | 0, h8 => exact ⟨rfl, (Option.some.inj h8).symm⟩
    | _ + 1, h8 => simp at h8
  have hb : b0.op = .copy 0 ∧ name q = .unit (k.th t) n 0 0 := by
    have hm := List.mem_of_getElem? h9
    rw [hun] at hm
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> simp [Op.mapR, Access.signal] at h11
      exact ⟨rfl, h11⟩
    · split at hm
      · cases hm
      · rw [List.mem_singleton] at hm; subst hm; simp [Op.mapR] at h11
  obtain ⟨i1, b1, q1, q2, q3⟩ := Prog.unit_ev h2 hb.2 hr (b0 := ⟨ls, .read .weak (.feed .src) u0⟩) (by rw [k9]; rfl)
  obtain rfl : i1 = i0 := hinj (q2.trans h6.symm)
  have hq : W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) u0⟩ := by
    rw [q1]
    rcases b1 with ⟨f, op⟩
    obtain ⟨q4, q5⟩ := Access.mk.inj q3
    simp only at q4; subst q4
    cases op <;> simp [Op.mapR] at q5
    obtain ⟨rfl, rfl, rfl⟩ := q5; rfl
  have hrd : W.H.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have me : W.Mine q := ⟨t, by simp [Exec.thOf, hq, F.issue]⟩
  refine (W.ha.wf.rv_wf q hrd).number fun w l hrf => ?_
  obtain ⟨hw, -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
  -- where it reads
  obtain ⟨m, o, rfl⟩ : ∃ m o, l = (none, .heap m o) := by
    have : l ∈ ls.map k.byte := by rw [← World.fp_unit hq]; exact hl2
    obtain ⟨l0, h1, rfl⟩ := List.mem_map.1 this
    obtain ⟨v, l', h3, rfl⟩ := k2 _ h1
    obtain ⟨a, A, -, -, -, rfl⟩ := allocLoc_byte h3
    exact ⟨_, _, k.byte_heap ..⟩
  refine Run.loads_fed T N hw hl1 ?_
  have hz : At.size = 3699186432 := rfl
  have hs : At.sharedInner = 325393152 := rfl
  have ht : At.token = 165449472 := rfl
  rcases World.touches World.tails TA me (.inl hrd) hl2 with ⟨_, _, _, _, L, _, _, _⟩ | ⟨t, i, j, a, L, _, _⟩ | ⟨t, i, _, b, _, ev, _, _, _, _, _, h⟩ | ⟨_, _, ev, h, _, _⟩
  · have := L.ev; rw [hq] at this; cases this
  · have := L.ev; rw [hq] at this; cases this
  · have hg := W.set.gpu
    rcases h with ⟨-, h1, h2, h3⟩ | ⟨-, rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨x, -, rfl⟩
    · exact .inl ⟨h1, by omega⟩
    · exact .inl ⟨hg, by omega⟩
    · exact .inl ⟨hg, by omega⟩
    · exact .inr (Nat.le_of_not_lt fun h => tensor_ne h rfl)
  · simp [Exec.Writes, Exec.acc?, hq, Op.writes] at h
end Lachesis.MegaMoeEightGpus
