import Kernels.MoeGemmSecond.Heap
import Kernels.MoeGemmSecond.World

/-! # The bytes of shared and of global memory are used well -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

theorem number_of {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} (ha : G.Admitted) {r : E} (hr : G.Reads r) (h : ∀ w l, G.rf w l r → ∃ n, G.wv w = .num n) : ∃ n, G.rv r = .num n :=
  (ha.wf.rv_wf r hr).number fun w l hw => by obtain ⟨n, hn⟩ := h w l hw; rw [hn]; rfl

/-- What a read whose places are all fed returns. -/
theorem fed_value {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} (ha : G.Admitted) {r : E} (hr : G.Reads r) (ho : G.obj r = false) (hf : ∀ l, G.In r l → G.FedAt l) : ∃ n, G.rv r = .num n := by
  refine number_of ha hr fun w l hrf => ?_
  obtain ⟨hw, hr', hwl, hrl⟩ := ha.wf.rf_wf w l r hrf
  rcases hf l hrl hr' (by rintro ⟨_, _, h⟩; simp [Exec.Reads, acc?, h] at hr) ho hrl hw hwl with hnum | hc | ⟨x, hx, hxl, hwx, hne, hc⟩
  · exact hnum
  · exact absurd hc (ha.not_cause_rf hrf)
  · exact (ha.no_read_overwritten hrf hx hxl (by rintro rfl; exact ha.wf.co_irrefl _ hwx) hne hc hwx).elim

theorem Rg.big {b s p : Nat} (h : Rg b s p) : 8192 ≤ p := by
  obtain ⟨-, h2, h3, -⟩ := h
  unfold offB tokAt wtAt sfaAt sfbAt at h3; split at h3 <;> (try split at h3) <;> (try split at h3) <;> omega

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g β κ κ' : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- A copy's source is what its unit read. -/
theorem copy_src {fp : Fp} {q : E} (he : H.ev e = .unit i0 ⟨fp, .copy q⟩) (D : Doo t x i 0 (.issue c') i0) (hc : ∃ n o c1 o1 f0, x.act = .load n o c1 o1 f0) : ∃ s v, H.ev q = .unit i0 ⟨s, .read .weak (.feed .src) v⟩ ∧ ∀ l ∈ s, Given k d l := by
  rcases W.evu he with ⟨t', i', x', r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, h'⟩
  · obtain ⟨⟨r1, hs⟩, hev⟩ := D
    have h1 := hw.issue
    rw [hev] at h1
    simp only [Event.own.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := h1
    have := hs.tag.symm.trans hw.seen.tag; cases this
    obtain ⟨n, o, c1, o1, f0, ha⟩ := hc
    have hd := hw.seen.is
    unfold Is at hd
    have hac := hw.acc
    have hr := hw.read; have hr2 := hw.rmw; have hcp := hw.copy
    rw [ha] at hd hac
    cases hac with
    | loadS => have := hr _ _ _ rfl; cases this
    | loadE => have := hr2 _ _ _ _ rfl; cases this
    | loadW hg =>
      obtain ⟨e1, h5, b2, b2', h6, h7, h8, h9⟩ := hcp _ rfl
      simp only [Op.copy.injEq] at h5; subst h5
      cases hd with
      | load hs' hg' hf' =>
        simp at h6; subst h6
        obtain ⟨fp2, op2⟩ := b2'
        have h10 := h9 _ _ _ rfl
        simp only at h8 h10; subst h8 h10
        exact ⟨_, _, h7, hs'.2⟩
  · cases h'.1

theorem load_num {fp : Fp} {q : E} (he : H.ev e = .unit i0 ⟨fp, .copy q⟩) (D : Doo t x i 0 (.issue .bulkMb) i0) : ∃ n, H.wv e = .num n := by
  have hx : ∃ n o c1 o1 f0, x.act = .load n o c1 o1 f0 := by
    rcases W.evu he with ⟨t', i', x', r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, h'⟩
    · obtain ⟨⟨r1, hs⟩, hev⟩ := D
      have h1 := hw.issue
      rw [hev] at h1
      simp only [Event.own.injEq, Prod.mk.injEq, Ev.issue.injEq] at h1
      obtain ⟨rfl, ⟨-, rfl⟩, -, rfl⟩ := h1
      have := hs.tag.symm.trans hw.seen.tag; cases this
      have := hw.op
      unfold Act.op at this; split at this <;> simp_all
    · cases h'.1
  obtain ⟨s, v, hq, hg⟩ := W.copy_src he D hx
  have : H.wv e = H.rv q := by simp [Exec.wv, he, acc?]
  rw [this]
  refine number_of W.ha (by simp [Exec.Reads, acc?, hq, Op.reads]) fun w l hrf => ?_
  obtain ⟨hw, -, hwl, hrl⟩ := W.ha.wf.rf_wf _ _ _ hrf
  exact W.given_src (hg l (by simpa [Exec.In, Exec.fp, hq] using hrl)) hw hwl

theorem Stg.data (h : Stg k d runs P ts H c g β κ e) : H.Data e ∧ (H.Writes e → ∃ n, H.wv e = .num n) ∧ (H.Reads e → κ = 1 ∨ κ = 3) ∧ (H.Writes e → κ = 0 ∨ κ = 2) := by
  cases h with
  | copy D hc hw hl hn h4 he hf => exact ⟨.copy he, fun _ => W.load_num he D, by simp [Exec.Reads, acc?, he, Op.reads], by simp⟩
  | load D => exact ⟨.read D.ev, by simp [Exec.Writes, acc?, D.ev, Op.writes], by simp, by simp [Exec.Writes, acc?, D.ev, Op.writes]⟩
  | turn D => exact ⟨.write D.ev, fun _ => ⟨_, by simp [Exec.wv, acc?, D.ev]; rfl⟩, by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp⟩
  | use D ha hc hw hl hn h4 he hne hf => exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], by simp, by simp [Exec.Writes, acc?, he, Op.writes]⟩

theorem Buf.data (h : Buf k d runs P ts H c r p κ e) : H.Data e ∧ (H.Writes e → ∃ n, H.wv e = .num n) ∧ (H.Reads e → κ = 1) ∧ (H.Writes e → κ = 0) := by
  cases h with
  | mat D => exact ⟨.write D.ev, fun _ => ⟨_, by simp [Exec.wv, acc?, D.ev]; rfl⟩, by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp⟩
  | send D hc hw hl hn he hf hp => exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], by simp, by simp [Exec.Writes, acc?, he, Op.writes]⟩

omit W in
theorem by_inj {c c' o o' n : Nat} (hn : 0 < n) (h : by_ c o n = by_ c' o' n) : o = o' := by
  have h1 : sm c o ∈ by_ c' o' n := by rw [← h]; exact mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
  have h2 : sm c' o' ∈ by_ c o n := by rw [h]; exact mem_by.2 ⟨o', rfl, le_rfl, by omega⟩
  have a := sm_by h1; have b := sm_by h2; omega

/-- A lane's stores of a matrix store, by their number. -/
theorem mat_index {rc : Rec} {fp : Fp} (hs : Seen k d runs P ts t i x rc) (hj : (rc.own[2]?).bind (·[j]?) = some (.acc ⟨fp, .write .weak n⟩)) : j < 8 ∧ ∃ r b, b < 2 ∧ x.n = 64 * r + 8 + 6 * b ∧ fp = by_ t.1 (4096 * (r % 2) + cellAt (wp t) (ln t) b j) 2 := by
  have hd := hs.is
  unfold Is at hd
  generalize hx : x.act = a at hd
  cases hd <;> try (exfalso; (rcases j with _ | _ | j <;> simp [met, allocLast, handWait] at hj); done)
  case dealloc blk => exfalso; by_cases hl : ln t = 0 <;> cases blk <;> rcases j with _ | _ | j <;> simp [met, hl] at hj
  case stmat q o mt vs hv =>
    obtain ⟨-, -, r, -, b, hb, hn, rfl⟩ := at_mat (stands _ _ _ _ hs.mem) hx
    simp only [met, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨⟨fp', v'⟩, hz, he⟩ := hj
    have hj8 : j < 8 := by
      have := (List.getElem?_eq_some_iff.1 hz).1
      rw [List.length_zip, hv] at this; omega
    have hfp := (List.getElem?_zip_eq_some.1 hz).1
    rw [stFps_get hj8] at hfp
    simp only [Option.some.injEq] at hfp
    obtain ⟨rfl, -⟩ : fp' = fp ∧ v' = n := by simpa using he
    refine ⟨hj8, r, b, hb, hn, ?_⟩
    rw [← hfp]; congr 1; unfold cellAt; omega

theorem stv_index {rc : Rec} {fp : Fp} (hs : Seen k d runs P ts t i x rc) (hj : (rc.own[0]?).bind (·[j]?) = some (.acc ⟨fp, .write .weak n⟩)) : ∃ o : Nat → Nat, x.act = .stv o ∧ fp = by_ t.1 (o (ln t) + 4 * j) 4 := by
  have hd := hs.is
  unfold Is at hd
  generalize hx : x.act = a at hd
  cases hd <;> try (exfalso; (rcases j with _ | _ | j <;> simp [met] at hj); done)
  case cp => exact absurd (List.mem_of_getElem? hj) (by simp)
  case stv o vs hv =>
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨⟨j', v'⟩, hz, he⟩ := hj
    have h1 := (List.getElem?_zip_eq_some.1 hz).1
    obtain rfl : j = j' := by
      have h2 := (List.getElem?_eq_some_iff.1 h1).2
      simpa using h2
    simp only [Ev.acc.injEq, Access.mk.injEq] at he
    exact ⟨o, rfl, he.1.symm⟩

theorem Stg.inj (h : Stg k d runs P ts H c g β κ a) (h' : Stg k d runs P ts H c g β κ b) (hκ : κ = 0 ∨ κ = 2) (hl : H.In a (sm c p)) (hl' : H.In b (sm c p)) : a = b ∨ H.SameUnit a b ∧ H.operand? b = none := by
  cases h with
  | copy D hc hw hl hn h4 he hf =>
    cases h' with
    | copy D' hc' hw' hl' hn' h4' he' hf' =>
      have h3 := W.lead_ext hl hl' (hc.trans hc'.symm) (hw.trans hw'.symm)
      subst h3
      have := W.issue_eq D D' (hn.1.trans hn'.1.symm) (hn.2.trans hn'.2.symm)
      subst this
      exact .inr ⟨⟨_, by simp [issueOf, he]; rfl, by simp [issueOf, he']⟩, by simp [operand?, acc?, he', Op.operand?]⟩
  | @turn t _ _ _ _ _ D hc hw hb hn h4 ho =>
    cases h' with
    | @turn t' _ _ _ _ _ D' hc' hw' hb' hn' h4' ho' =>
      left
      obtain ⟨j, hj, rfl⟩ := ho; obtain ⟨j', hj', rfl⟩ := ho'
      rw [Exec.In, Exec.fp, D.ev] at hl; rw [Exec.In, Exec.fp, D'.ev] at hl'
      obtain ⟨-, a1, a2⟩ := sm_by (show sm c p ∈ by_ _ _ _ from hl); obtain ⟨-, a3, a4⟩ := sm_by (show sm c p ∈ by_ _ _ _ from hl')
      obtain ⟨h1, rfl⟩ : ln t = ln t' ∧ j = j' := by omega
      have h3 := thr_ext (hc.trans hc'.symm) (hw.trans hw'.symm) h1
      subst h3
      obtain ⟨⟨r, hs⟩, h5⟩ := D; obtain ⟨⟨r', hs'⟩, h6⟩ := D'
      obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hn.1, hn'.1, hn.2, hn'.2])
      obtain ⟨j1, j2, b1, b2, b3⟩ := W.index_eq hs h5 h6
      refine b3 ?_
      obtain ⟨o1, c1, c2⟩ := W.stv_index hs b1
      obtain ⟨o2, c3, c4⟩ := W.stv_index hs b2
      rw [c1] at c3; cases c3
      have := by_inj (by decide) c2; have := by_inj (by decide) c4
      omega
  | load => omega
  | use => omega

theorem Buf.inj (h : Buf k d runs P ts H c r p 0 a) (h' : Buf k d runs P ts H c r p 0 b) : a = b := by
  cases h with
  | mat D hs hj hc hw hn hb hp =>
    cases h' with
    | mat D' hs' hj' hc' hw' hn' hb' hp' =>
      rename_i t x i n rc h j t' x' i' n' rc' h' j'
      have h8 := W.lt8 t; have h8' := W.lt8 t'
      have e1 : wp t = t.2.val / 32 := rfl
      have e2 : wp t' = t'.2.val / 32 := rfl
      have hl : ln t < 32 := Nat.mod_lt _ (by decide)
      have hl' : ln t' < 32 := Nat.mod_lt _ (by decide)
      obtain ⟨h1, h2, rfl, rfl⟩ := cellAt_inj (p := p - 4096 * (r % 2)) ⟨hw, by omega⟩ ⟨hw', by omega⟩ hl hl' hb.1 hb'.1 hb.2 hb'.2 (by omega) (by omega)
      have h3 : t = t' := thr_ext (hc.trans hc'.symm) h1 h2
      subst h3
      obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hn.1, hn'.1, hn.2, hn'.2])
      obtain ⟨j1, j2, a1, a2, a3⟩ := W.index_eq hs D.ev D'.ev
      refine a3 ?_
      have hcell {j j' : Nat} (hj8 : j < 8) (hj8' : j' < 8) (h2 : cellAt (wp t) (ln t) h j = cellAt (wp t) (ln t) h j') : j = j' :=
        (cellAt_inj (p := cellAt (wp t) (ln t) h j) ⟨hw, by omega⟩ ⟨hw, by omega⟩ hl hl hb.1 hb.1 hj8 hj8' ⟨le_rfl, by omega⟩ (by omega)).2.2.2
      obtain ⟨b1, r1, h4, h5, h6, h7⟩ := W.mat_index hs a1
      obtain ⟨b2, r2, h4', h5', h6', h7'⟩ := W.mat_index hs a2
      have e3 := by_inj (by decide) h7; have e4 := by_inj (by decide) h7'
      have h9 := hn.2
      obtain ⟨rfl, rfl⟩ : r1 = r ∧ h4 = h := by omega
      obtain ⟨rfl, rfl⟩ : r2 = r1 ∧ h4' = h4 := by omega
      have k1 := hcell hb.2 b1 (by omega)
      have k2 := hcell hb.2 b2 (by omega)
      omega

variable {done : Prop} (hX : (k.prog d).Executes runs H) (hL : done → Done k d runs F' z)
include hX hL

/-- What a load, a commit or a product does in another block is within that block's life. -/
theorem life_use (hd : done) {b1 : Access Loc E .unit} (D : Doo t x i 0 (.issue c') i0) (hw : wp t = 1) (hl : Lead t) (hcm : c'.committed = true) (hx : x.ph = 1 ∧ x.n < 64 * (16 * o + 15) + 20) (hit : o < its k t.1) (hc : t.1.val = ld c) (hc' : c < 148)
    (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) : H.InLifetime c e := by
  have h1 := W.past_big (k := k) (d := d) t.1
  refine W.life (hL hd) hX (by rw [hc, ld_idem]) hc' D (by unfold Entry.at_ Entry.key; rw [hx.1]; omega) (.inr (by simp [issueOf, he])) fun u x' i' w b hu Db => ?_
  exact W.last_work Db D hw hl (by rw [hc]; unfold ld; omega) hcm hx hit he ho (by rw [hc, hu, ld_idem])

/-- A stage's or a store buffer's byte. -/
theorem protect_shared (hc : c < 148) (hp : p < 212992) : H.Protected (sm c p) done := by
  have hs := (W.sp_sm c p)
  refine .of_plain (T := fun e => H.In e (sm c p) ∧ ((p < 8192 ∧ ∃ r < 8 * its k c, ∃ κ < 2, Buf k d runs P ts H c r p κ e) ∨ ∃ g < 16 * its k c, ∃ β, (β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) ∧ ∃ κ < 4, Stg k d runs P ts H c g β κ e ∧ Rg β (g % 8) p)) W.ha ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e hi _ hl
    exact ⟨hl, (W.shared_at hp hi hl).2⟩
  · intro w hi hl
    rw [W.init_val hi hl, sm_eq]; rfl
  · rintro e ⟨-, ⟨-, r, -, κ, -, h⟩ | ⟨g, -, β, -, κ, -, h, -⟩⟩
    · exact (Buf.data W h).1
    · exact (Stg.data W h).1
  · rintro e ⟨-, ⟨-, r, -, κ, -, h⟩ | ⟨g, -, β, -, κ, -, h, -⟩⟩ hw
    · exact (Buf.data W h).2.1 hw
    · exact (Stg.data W h).2.1 hw
  · rintro a b ⟨hla, ha⟩ ⟨hlb, hb⟩ hw hne hu
    rcases ha with ⟨hp8, r, hr, κ, hκ, h⟩ | ⟨g, hg, β, hβ, κ, hκ, h, hR⟩ <;> rcases hb with ⟨hp8', r', hr', κ', hκ', h'⟩ | ⟨g', hg', β', hβ', κ', hκ', h', hR'⟩
    · obtain rfl := (Buf.data W h).2.2.2 hw
      rcases Nat.lt_trichotomy r r' with hlt | rfl | hlt
      · exact .inl (Buf.lt W h h' hr' hne (.inl hlt) (.inl rfl))
      · obtain rfl | rfl : κ' = 0 ∨ κ' = 1 := by omega
        · exact (hne (Buf.inj W h h')).elim
        · exact .inl (Buf.lt W h h' hr' hne (.inr ⟨rfl, rfl, rfl⟩) (.inl rfl))
      · exact .inr (Buf.lt W h' h hr hne.symm (.inl hlt) (.inr rfl))
    · have := hR'.big; omega
    · have := hR.big; omega
    · obtain ⟨rfl, hs8⟩ := Rg.inj hR hR'
      have hw' := (Stg.data W h).2.2.2 hw
      rcases Nat.lt_trichotomy g g' with hlt | rfl | hlt
      · exact .inl (Stg.lt W h h' hs8 hκ hκ' hc hg hg' hβ hne (.inl hlt))
      · rcases Nat.lt_trichotomy κ κ' with hlt | rfl | hlt
        · exact .inl (Stg.lt W h h' hs8 hκ hκ' hc hg hg' hβ hne (.inr ⟨rfl, hlt⟩))
        · rcases Stg.inj W h h' hw' hla hlb with h | h
          · exact (hne h).elim
          · have := hu h.1; rw [h.2] at this; cases this
        · exact .inr (Stg.lt W h' h hs8.symm hκ' hκ hc hg' hg hβ hne.symm (.inr ⟨rfl, hlt⟩))
      · exact .inr (Stg.lt W h' h hs8.symm hκ' hκ hc hg' hg hβ hne.symm (.inl hlt))
  · rintro e ⟨hle, ⟨hp8, r, hr, κ, hκ, h⟩ | ⟨g, hg, β, hβ, κ, hκ, h, hR⟩⟩ hrd
    · obtain rfl := (Buf.data W h).2.2.1 hrd
      right
      obtain ⟨a, ha⟩ := Buf.source W h hr
      have hne : a ≠ e := by
        rintro rfl
        cases ha with | mat D => cases h with | send D' _ _ _ _ he => rw [D.ev] at he; cases he
      exact ⟨a, ⟨(Buf.lc W ha).2, .inl ⟨hp8, r, hr, 0, by decide, ha⟩⟩, by cases ha with | mat D => simp [Exec.Writes, acc?, D.ev, Op.writes], (Buf.lc W ha).2, hne, Buf.lt W ha h hr hne (.inr ⟨rfl, rfl, rfl⟩) (.inl rfl)⟩
    · right
      have hκ' := (Stg.data W h).2.2.1 hrd
      obtain ⟨a, ha⟩ := Stg.source W h hX hκ' hc hg hβ
      have hw : H.Writes a := by cases ha with | copy D _ _ _ _ _ he => simp [Exec.Writes, acc?, he, Op.writes]
      have hl : H.In a (sm c p) := by cases ha with | copy D _ _ _ _ _ he hf => simp only [Exec.In, Exec.fp, he]; exact (hf _).2 (mem_by.2 ⟨p, rfl, hR.2.2.1, hR.2.2.2⟩)
      have hne : a ≠ e := by
        rintro rfl
        have h0 := (Stg.data W ha).2.2.1 hrd; omega
      exact ⟨a, ⟨hl, .inr ⟨g, hg, β, hβ, 0, by decide, ha, hR⟩⟩, hw, hl, hne, Stg.lt W ha h rfl (by decide) hκ hc hg hg hβ hne (.inr ⟨rfl, by omega⟩)⟩
  · intro hd e hrem
    rw [hs.2]
    obtain ⟨hm, hl, -, hne⟩ := id hrem
    rw [hs.2] at hne
    have own {t : Thread k} {x : Entry} {i j : Nat} {y : Ev Loc} (D : Doo t x i j y e) (hc : t.1.val = c) : H.InLifetime c e := (hne (by rw [originCta, D.ev]; exact (W.cta_own D.ev).trans hc)).elim
    have unit_ {t : Thread k} {x : Entry} {i j : Nat} {y : Ev Loc} {i0 : E} {b : Access Loc E .unit} (D : Doo t x i j y i0) (he : H.ev e = .unit i0 b) (hc : t.1.val = c) : H.InLifetime c e := (hne (by rw [originCta, he]; exact (W.cta_own D.ev).trans hc)).elim
    obtain ⟨-, ⟨-, r, hr, κ, hκ, h⟩ | ⟨g, hg, β, hβ, κ, hκ, h, hR⟩⟩ := W.shared_at hp hrem.not_init hl
    · cases h with
      | mat D _ _ hc => exact own D hc
      | send D hc _ _ _ he => exact unit_ D he hc
    · cases h with
      | copy D hc _ _ _ _ he => exact unit_ D he hc
      | load D hc => exact own D hc
      | turn D hc => exact own D hc
      | @use t x i i0 _ a' _ _ D ha hc' hw hl hn h4 he =>
        exact W.life_use hX hL hd D hw hl ha.2.1 (o := g / 16) ⟨hn.1, by omega⟩ (by rw [W.its_ld (c := t.1) (o := c) (by rw [hc', ld_idem])]; omega) hc' hc he rfl
end Play
end Lachesis.MoeGemmSecond
