import Kernels.TopK.Launch
import Proofs.Kit.ByLocation
import Proofs.Kit.Warp.Protect
import Proofs.Kit.Warp.Valid

/-! # Every run of a planned launch is right -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {End : Nat → Mem → Prop} {N N' B : Nat}

theorem init_par (h : Setup k d) {l : Loc} (hl : IsPar l) : ∃ n, (k.prog d).init l = .num n := by
  obtain ⟨b, rfl⟩ := hl
  exact ⟨_, KLaunch.init_arg h.admits (by simp [h.params]) (show d.params[0]? = some parameter by rw [h.params]; rfl) b⟩

/-- An action that has its places does not fail. -/
theorem Effs.sure {e : Env Reg Loc} {a : Act} {ans : List Nat} {xs : List Eff} {m c : Nat} {r : Rec} (h : Effs e a ans xs) (hd : Did e m c a ans r) : r ≠ failRec := by
  intro hr
  cases hd with
  | ldNot he => cases h with | ld h2 => rw [he] at h2; cases h2
  | stNot he => cases h with | st h2 => rw [he] at h2; cases h2
  | atomNot he => cases h with | atom h2 => rw [he] at h2; cases h2
  | mapaNot he => cases h with | mapa h2 => rw [he] at h2; cases h2
  | pollNot he => cases h with | poll h2 => rw [he] at h2; cases h2
  | mbInitNot he =>
    cases h with
    | mbInit h2 h3 =>
      obtain ⟨c, h4, -⟩ := mbCount_some h3
      rcases he with h5 | h5
      · rw [h2] at h5; cases h5
      · rw [h4] at h5; cases h5
  | expectNot he =>
    cases h with
    | expect h2 =>
      rcases he with h5 | h5
      · rw [h2] at h5; cases h5
      · cases h5
  | copyNot he =>
    cases h with
    | copy h2 h3 h4 h5 =>
      refine he ?_
      rw [Nat.mod_eq_of_lt (h5.2.2.trans (by norm_num)), h2, h3, h4]; exact ⟨h5.1, rfl, rfl, rfl⟩
  | ld | st => simp [failRec, List.map_eq_cons_iff] at hr
  | _ => simp [failRec, meetRec, arrRec, awaitRec, barRec, tileRec] at hr

/-- **The two forms of an access**: weak, of data; or of an object or a word that atomics change, in shared memory where it is of bytes. -/
theorem World.forms (W : World k d T0 runs G n) {e : E} (hi : ¬G.IsInit e) {a} (ha : a ∈ G.acc? e) : (G.strong e = false ∧ G.obj e = false ∧ ((G.Reads e → ∃ z, G.rv e = .num z) → a.2.defined = true) ∧ (G.Writes e → (∃ z, G.wv e = .num z) ∨ ∃ rd j ls v, G.wv e = G.rv rd ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩)) ∨
    (∃ l, G.In e l) ∧ ∀ l, G.In e l → (IsB l → ∃ v c o, l = .byte v (some (c, none)) o) ∧ (¬IsB l → ¬G.mbUpdate e) := by
  have odd {c m w : Nat} {i : Fin 16} {l : Loc} (h : l = .meet c w full m ∨ l = .bar c i ∨ l = .cround c m) : (IsB l → ∃ v c o, l = .byte v (some (c, none)) o) := fun hB => by rcases h with rfl | rfl | rfl <;> exact hB.elim
  rcases W.every e with ⟨_, _, he⟩ | ⟨t, i, k', x, he⟩ | ⟨t, i, j, rd, cp, sg, dst, src, m, mb, ls, ld, lm, v, w, hlt, hr, hd, e1, e2, e3, e4, hc⟩
  · exact (hi ⟨_, _, he⟩).elim
  · cases x with
    | acc y =>
      obtain ⟨fp, o⟩ := y
      obtain ⟨_, j, r, h0, -, hr, hx, hdd⟩ := W.own he
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      simp [Exec.acc?, he] at ha; subst ha
      have hin : ∀ l, G.In e l ↔ l ∈ fp := fun l => by simp [Exec.In, Exec.fp, he, Ev.fp]
      have sh {al q p : Nat} (h : (env k d t).bytes (.sp .shared) al (q + 1) p = some fp) : (∃ l, G.In e l) ∧ ∀ l, G.In e l → (IsB l → ∃ v c o, l = .byte v (some (c, none)) o) ∧ (¬IsB l → ¬G.mbUpdate e) := by
        obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ (bytes_ne h)
        refine ⟨⟨l0, (hin l0).2 hl0⟩, fun l hl => ?_⟩
        obtain ⟨v, o, rfl⟩ := bytes_shared W.set h l ((hin l).1 hl)
        exact ⟨fun _ => ⟨_, _, _, rfl⟩, fun h => (h trivial).elim⟩
      have wd {l : Loc} (h1 : fp = [l]) (h2 : ∃ (c m w : Nat) (i : Fin 16), l = .meet c w full m ∨ l = .bar c i ∨ l = .cround c m) (h3 : ¬G.mbUpdate e) : (∃ l, G.In e l) ∧ ∀ l, G.In e l → (IsB l → ∃ v c o, l = .byte v (some (c, none)) o) ∧ (¬IsB l → ¬G.mbUpdate e) := by
        subst h1
        refine ⟨⟨l, (hin l).2 (.head _)⟩, fun l' hl => ⟨?_, fun _ => h3⟩⟩
        obtain rfl := List.mem_singleton.1 ((hin l').1 hl)
        obtain ⟨c, m, w, i, h2⟩ := h2; exact odd h2
      have read {v : Val} (h : o = .read .weak .ret v) : G.strong e = false ∧ G.obj e = false ∧ ((G.Reads e → ∃ z, G.rv e = .num z) → (o.mapR Empty.elim : Op E .thread).defined = true) ∧ (G.Writes e → (∃ z, G.wv e = .num z) ∨ ∃ rd j ls v, G.wv e = G.rv rd ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩) := by
        subst h
        refine ⟨by simp [Exec.strong, Exec.scope?, he, Exec.acc?, Op.scope?], by simp [Exec.obj, Exec.acc?, he, Op.obj], fun h => ?_, fun h => by simp [Exec.Writes, Exec.acc?, he, Op.writes] at h⟩
        obtain ⟨z, hz⟩ := h (by simp [Exec.Reads, Exec.acc?, he, Op.reads])
        have : v = .num z := by simpa [Exec.rv, Exec.acc?, he, Op.rv?] using hz
        subst this; rfl
      have write {v : Nat} (h : o = .write .weak v) : G.strong e = false ∧ G.obj e = false ∧ ((G.Reads e → ∃ z, G.rv e = .num z) → (o.mapR Empty.elim : Op E .thread).defined = true) ∧ (G.Writes e → (∃ z, G.wv e = .num z) ∨ ∃ rd j ls v, G.wv e = G.rv rd ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩) := by
        subst h
        exact ⟨by simp [Exec.strong, Exec.scope?, he, Exec.acc?, Op.scope?], by simp [Exec.obj, Exec.acc?, he, Op.obj], fun _ => rfl, fun _ => .inl ⟨v, by simp [Exec.wv, Exec.acc?, he]⟩⟩
      have nomb (h : ∀ s u b v, o = .rmw s u b v → (∀ a x, u ≠ .mb a x) ∧ u ≠ .mbInc) : ¬G.mbUpdate e := by
        rintro (⟨a, x, h1⟩ | h1) <;> simp only [Exec.upd?, Exec.acc?, he] at h1 <;> cases o <;> simp [Op.mapR] at h1
        · exact (h _ _ _ _ rfl).1 _ _ h1
        · exact (h _ _ _ _ rfl).2 h1
      rcases hdd with hq | hd | hf | hb
      · obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := hq
        · simp [h1] at hx
        · rw [h1] at hx
          rcases k' with _ | k'
          · have h2 := hq _ (List.mem_of_getElem? (by simpa using hx))
            cases o with
            | read s u v => 
              cases s <;> cases u <;> simp only [QuietEv] at h2
              exact .inl (read rfl)
            | _ => exact h2.elim
          · simp at hx
      · cases hd with
        | ld =>
          rcases k' with _ | k'
          · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
            obtain ⟨⟨f, v⟩, h1, h2⟩ := hx; cases h2; exact .inl (read rfl)
          · simp at hx
        | st =>
          rcases k' with _ | k'
          · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
            obtain ⟨⟨f, v⟩, h1, h2⟩ := hx; cases h2; exact .inl (write rfl)
          · simp at hx
        | atom hby | mbInit hby | expect hby => rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hx; obtain ⟨rfl, -⟩ := hx; exact .inr (sh hby)
        | poll hby => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hx <;> obtain ⟨rfl, -⟩ := hx <;> exact .inr (sh hby)
        | coll => rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> exact .inr (wd rfl ⟨_, _, _, 0, .inl rfl⟩ (nomb (by simp)))
        | bar => rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> first | exact .inr (wd rfl ⟨_, _, _, 0, .inl rfl⟩ (nomb (by simp))) | exact .inr (wd rfl ⟨_, 0, 0, _, .inr (.inl rfl)⟩ (nomb (by simp)))
        | arr => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [arrRec, meetRec, W.set.round] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> first | exact .inr (wd rfl ⟨_, _, _, 0, .inl rfl⟩ (nomb (by simp))) | exact .inr (wd rfl ⟨_, _, 0, 0, .inr (.inr rfl)⟩ (nomb (by simp)))
        | await => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [awaitRec, meetRec, W.set.round] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> first | exact .inr (wd rfl ⟨_, _, _, 0, .inl rfl⟩ (nomb (by simp))) | exact .inr (wd rfl ⟨_, _, 0, 0, .inr (.inr rfl)⟩ (nomb (by simp)))
        | copy => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [tileRec] at hx
        | pick | mapa => simp at hx
        | _ => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
      · subst hf; rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
      · cases hb with
        | off | arg => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp [StepOut.fail] at hx
        | lone => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> exact .inr (wd rfl ⟨_, _, _, 0, .inl rfl⟩ (nomb (by simp)))
    | _ => simp [Exec.acc?, he] at ha
  · rcases hc with rfl | rfl | rfl
    · simp [Exec.acc?, e2] at ha; subst ha
      refine .inl ⟨by simp [Exec.strong, Exec.scope?, e2, Exec.acc?, Op.scope?], by simp [Exec.obj, Exec.acc?, e2, Op.obj], fun h => ?_, fun h => by simp [Exec.Writes, Exec.acc?, e2, Op.writes] at h⟩
      obtain ⟨z, hz⟩ := h (by simp [Exec.Reads, Exec.acc?, e2, Op.reads])
      have : v = .num z := by simpa [Exec.rv, Exec.acc?, e2, Op.rv?] using hz
      subst this; rfl
    · simp [Exec.acc?, e3] at ha; subst ha
      exact .inl ⟨by simp [Exec.strong, Exec.scope?, e3, Exec.acc?, Op.scope?], by simp [Exec.obj, Exec.acc?, e3, Op.obj], fun _ => rfl, fun _ => .inr ⟨rd, _, _, _, by simp [Exec.wv, Exec.acc?, e3], e2⟩⟩
    · right
      obtain ⟨_, _, q', _, _, _, _, _, _, h1, h2, h3, h4, h5⟩ := hd.unit (by simp [tileRec])
      obtain ⟨-, -, rfl, -⟩ := tile_inj h2
      have hin : ∀ l, G.In e l ↔ l ∈ lm := fun l => by simp [Exec.In, Exec.fp, e4, Access.signal]
      obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ (bytes_ne h5)
      refine ⟨⟨l0, (hin l0).2 hl0⟩, fun l hl => ?_⟩
      obtain ⟨v, o, rfl⟩ := bytes_shared W.set h5 l ((hin l).1 hl)
      exact ⟨fun _ => ⟨_, _, _, rfl⟩, fun h => (h trivial).elim⟩

section
variable {S : Setup k d} (P : Plan S T0 M0 Inp Gx D End N N' B) (W : World k d T0 runs G n) (hlen : ∀ t, (runs t).length ≤ n t)
include P W hlen

omit P in
/-- An access of a byte is of a record, and in reach. -/
theorem at_record {e : E} {l : Loc} (hi : ¬G.IsInit e) (hl : G.In e l) (hB : IsB l) : ∃ (t : Thread k) (i : Nat), Of G e t i ∧ i < n t ∧ Reach k t l := by
  rcases W.places hi hl with ⟨t, i, r, k', fp, o, he, hle, hr, h, hl'⟩ | ⟨_, _, _, rfl⟩ | ⟨t, i, j, rd, cp, sg, dst, src, m, mb, ls, ld, lm, v, v', hlt, hr, hd, e1, e2, e3, e4, hR, hc⟩
  · refine ⟨t, i, .inl ⟨_, _, he⟩, lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hr).1 (hlen t), ?_⟩
    cases h with
    | data h => exact h l hl'
    | _ => simp at hl'; subst hl'; exact hB.elim
  · exact hB.elim
  · refine ⟨t, i, ?_, hlt, hR⟩
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inr ⟨_, _, _, _, e2, e1⟩
    · exact .inr ⟨_, _, _, _, e3, e1⟩
    · exact .inr ⟨_, _, _, _, e4, e1⟩

omit hlen in
theorem step_at (t : Thread k) (σ : Nat) : ∃ O Z rem, Stepped k d runs G n Inp Gx D (fun r => Home (blk S (S.rw_lt t.1) r)) (rw_ k t.1) σ O Z rem (last N N' B) := (P.steps W (S.rw_lt t.1)).1 σ

/-- **Two accesses of a byte, one a write, are in order.** -/
theorem in_order {a b : E} {l : Loc} (hB : IsB l) (ha : ¬G.IsInit a) (hb : ¬G.IsInit b) (hal : G.In a l) (hbl : G.In b l) (hw : G.Writes a) : Peace G a b := by
  obtain ⟨t, i, hO, hi, hR⟩ := at_record W hlen ha hal hB
  obtain ⟨t', i', hO', hi', hR'⟩ := at_record W hlen hb hbl hB
  obtain ⟨t1, i1, hwa⟩ := W.write_at hw hal hB ha
  obtain ⟨rfl, rfl⟩ := hO.unique hwa.of.1
  have ⟨_, hn1, hn2, hg⟩ := P.write W hwa
  have nope {p : Prop} (h : (IsPar l ∨ Inp l)) : p := (h.elim hn2 hn1).elim
  by_cases hrow : rw_ k t.1 = rw_ k t'.1
  swap
  · have hG : IsG l := (hR.row S hR' hB).resolve_right hrow
    obtain ⟨O, Z, rem, hs⟩ := step_at P W t' (cr (runs t') i')
    have hgl := hg hG
    by_cases hwb : G.Writes b
    · obtain ⟨t2, i2, hwb'⟩ := W.write_at hwb hbl hB hb
      obtain ⟨rfl, rfl⟩ := hO'.unique hwb'.of.1
      exact (P.gx _ _ l hrow hgl ((P.write W hwb').2.2.2 hG)).elim
    · rcases (hs.sound t' rfl (rnd (runs t') i')).reads t' i' b l ⟨rfl, hi', rfl, rfl⟩ hO' hbl hB hwb with h | ⟨h, -⟩
      · exact nope h
      · exact (h.away hG _ hrow hgl).elim
  rcases Nat.lt_trichotomy (cr (runs t) i) (cr (runs t') i') with h | h | h
  · obtain ⟨O, Z, rem, hs⟩ := step_at P W t' (cr (runs t') i')
    exact (hs.sound t' rfl (rnd (runs t') i')).peace l hB t' t i' i b a ⟨rfl, hi', rfl, rfl⟩ hO' hbl (.inr ⟨hi, .inr ⟨hrow, h⟩⟩) hO hal (.inr hw)
  · obtain ⟨O, Z, rem, hs⟩ := step_at P W t (cr (runs t) i)
    have hp : InPh runs n t.1 (rnd (runs t) i) (cr (runs t) i) t i := ⟨rfl, hi, rfl, rfl⟩
    have hp' : InPh runs n t'.1 (rnd (runs t') i') (cr (runs t) i) t' i' := ⟨rfl, hi', rfl, h.symm⟩
    have hS := hs.sound t rfl (rnd (runs t) i)
    have hS' := hs.sound t' hrow.symm (rnd (runs t') i')
    by_cases hc : t.1 = t'.1
    · rcases Nat.lt_trichotomy (rnd (runs t) i) (rnd (runs t') i') with h2 | h2 | h2
      · exact hS'.peace l hB t' t i' i b a hp' hO' hbl (.inr ⟨hi, .inl ⟨by rw [hc], h2⟩⟩) hO hal (.inr hw)
      · exact hS'.peace l hB t' t i' i b a hp' hO' hbl (.inl ⟨by rw [hc], hi, h2, rfl⟩) hO hal (.inr hw)
      · exact (hS.peace l hB t t' i i' a b hp hO hal (.inr ⟨hi', .inl ⟨by rw [hc], h2⟩⟩) hO' hbl (.inl hw)).symm
    · have hrk : rk k t.1 ≠ rk k t'.1 := fun h' => hc (Fin.ext (by have h1 := ctaOf_self (k := k) t.1; have h2 := ctaOf_self (k := k) t'.1; rw [← h1, hrow, h', h2]))
      have hOa := hS.own t i a l hp hO hal hB hw
      by_cases hwb : G.Writes b
      · exact (hs.apart _ (S.rk_lt t) _ (S.rk_lt t') hrk.symm l hOa (hS'.own t' i' b l hp' hO' hbl hB hwb)).elim
      · rcases hS'.reads t' i' b l hp' hO' hbl hB hwb with h' | ⟨h', -⟩
        · exact nope h'
        · exact (h'.others t i a hrow (fun h => hc (Fin.ext h)) rfl hwa).elim
  · obtain ⟨O, Z, rem, hs⟩ := step_at P W t (cr (runs t) i)
    exact ((hs.sound t rfl (rnd (runs t) i)).peace l hB t t' i i' a b ⟨rfl, hi, rfl, rfl⟩ hO hal (.inr ⟨hi', .inr ⟨hrow.symm, h⟩⟩) hO' hbl (.inl hw)).symm

/-- What an access of a byte is. -/
theorem well {e : E} {l : Loc} (hi : ¬G.IsInit e) (hl : G.In e l) (hB : IsB l) : Well G Inp e l := by
  obtain ⟨t, i, hO, hin, hR⟩ := at_record W hlen hi hl hB
  obtain ⟨O, Z, rem, hs⟩ := step_at P W t (cr (runs t) i)
  exact (hs.sound t rfl (rnd (runs t) i)).well t i e l ⟨rfl, hin, rfl, rfl⟩ hO hl hB

/-- An mbarrier is begun before all else that is written there. -/
theorem from_begun {t0 : Thread k} {i0 : Nat} {w0 e : E} {fp : Fp} {cnt : MbCount} (h0 : G.ev w0 = .own t0 (t0, i0) 0 (.acc ⟨fp, .fresh cnt⟩)) {l : Loc} (hl : l ∈ fp) (hel : G.In e l) (hw : G.Writes e) (hi : ¬G.IsInit e) :
    ∃ t i, InPh runs n t.1 (rnd (runs t) i) (cr (runs t) i) t i ∧ Of G e t i ∧ i0 < n t0 ∧ rw_ k t0.1 = rw_ k t.1 ∧ (InPh runs n t.1 (rnd (runs t) i) (cr (runs t) i) t0 i0 ∨ Old k runs t.1 (rnd (runs t) i) (cr (runs t) i) t0 i0) := by
  have hB := W.fresh_isB h0 l hl
  have hl0 : G.In w0 l := by simp [Exec.In, Exec.fp, h0, Ev.fp, hl]
  have hw0 : G.Writes w0 := by simp [Exec.Writes, Exec.acc?, h0, Op.writes]
  have hi0 : ¬G.IsInit w0 := not_init_own h0
  obtain ⟨t, i, hO, hin, hR⟩ := at_record W hlen hi hel hB
  obtain ⟨t1, i1, hO1, hin1, hR1⟩ := at_record W hlen hi0 hl0 hB
  obtain ⟨rfl, rfl⟩ := hO1.unique (.inl ⟨_, _, h0⟩)
  have hsh : ¬IsG l := by
    obtain ⟨a, ha⟩ := W.fresh_by h0
    obtain ⟨v, o, rfl⟩ := bytes_shared W.set ha l hl
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
  have hrow : rw_ k t1.1 = rw_ k t.1 := (hR1.row S hR hB).resolve_left hsh
  obtain ⟨O, Z, rem, hs⟩ := step_at P W t1 (cr (runs t1) i1)
  obtain ⟨hσ, hb⟩ := (hs.sound t1 rfl (rnd (runs t1) i1)).first t1 i1 w0 fp cnt ⟨rfl, hin1, rfl, rfl⟩ h0
  refine ⟨t, i, ⟨rfl, hin, rfl, rfl⟩, hO, hin1, hrow, ?_⟩
  rcases Nat.eq_zero_or_pos (cr (runs t) i) with h1 | h1
  swap
  · exact .inr (.inr ⟨hrow, by omega⟩)
  have hc : t1.1 = t.1 := by
    by_contra hc
    have hrk : rk k t1.1 ≠ rk k t.1 := fun h' => hc (Fin.ext (by have h1 := ctaOf_self (k := k) t1.1; have h2 := ctaOf_self (k := k) t.1; rw [← h1, hrow, h', h2]))
    exact hs.apart _ (S.rk_lt t1) _ (S.rk_lt t) hrk.symm l ((hs.sound t1 rfl (rnd (runs t1) i1)).own t1 i1 w0 l ⟨rfl, hin1, rfl, rfl⟩ hO1 hl0 hB hw0) ((hs.sound t hrow.symm (rnd (runs t) i)).own t i e l ⟨rfl, hin, rfl, by omega⟩ hO hel hB hw)
  rcases Nat.eq_zero_or_pos (rnd (runs t) i) with h2 | h2
  · exact .inl ⟨by rw [hc], hin1, by omega, by omega⟩
  · exact .inr (.inl ⟨by rw [hc], by omega⟩)

/-- **An mbarrier's writes in the whole run**: its beginning, one arrival and one signal at most. -/
theorem one_mb {t0 : Thread k} {i0 : Nat} {w0 : E} {fp : Fp} {cnt : MbCount} (h0 : G.ev w0 = .own t0 (t0, i0) 0 (.acc ⟨fp, .fresh cnt⟩)) : ∃ tx : Nat, OneMb G fp w0 tx := by
  have hi0 : ¬G.IsInit w0 := not_init_own h0
  have hw0 : G.Writes w0 := by simp [Exec.Writes, Exec.acc?, h0, Op.writes]
  have fact {e : E} {tx : Int} (he : IsExp G fp tx e ∨ IsSig G fp tx e) : G.Writes e ∧ G.fp e = fp ∧ ¬G.IsInit e ∧ e ≠ w0 := by
    rcases he with ⟨t, i, v, h⟩ | ⟨j, v, h⟩
    · exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], by simp [Exec.fp, h, Ev.fp], not_init_own h, by rintro rfl; rw [h] at h0; simp at h0⟩
    · exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes, Access.signal], by simp [Exec.fp, h, Access.signal], (by rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'), (by rintro rfl; rw [h] at h0; cases h0)⟩
  -- each write there
  have each {e : E} {l : Loc} (hl : l ∈ fp) (hel : G.In e l) (hw : G.Writes e) (hi : ¬G.IsInit e) (hne : e ≠ w0) : cnt.1 = 1 ∧ ∃ tx : Nat, tx < 2 ^ 20 ∧ (IsExp G fp tx e ∨ IsSig G fp tx e ∧ 0 < tx) ∧
      ∀ e' l', l' ∈ fp → G.In e' l' → G.Writes e' → ¬G.IsInit e' → e' ≠ w0 → (∀ l ∈ fp, G.In e' l) → (IsExp G fp tx e' ∧ (IsExp G fp tx e → e' = e)) ∨ (IsSig G fp tx e' ∧ (IsSig G fp tx e → e' = e)) := by
    obtain ⟨t, i, hp, hO, hi0', hrow, h1⟩ := from_begun P W hlen h0 hl hel hw hi
    obtain ⟨O, Z, rem, hs⟩ := step_at P W t (cr (runs t) i)
    obtain ⟨hc, hpast, tx, htx, hk, hall⟩ := ((hs.sound t rfl (rnd (runs t) i)).mb t0 i0 w0 fp cnt hi0' h1 h0 t i e l hp hO hl hel hw).resolve_left hne
    refine ⟨hc, tx, htx, hk, fun e' l' hl' hel' hw' hi' hne' hcov => ?_⟩
    obtain ⟨t', i', hp', hO', -, hrow', h1'⟩ := from_begun P W hlen h0 hl' hel' hw' hi'
    obtain ⟨O', Z', rem', hs'⟩ := step_at P W t' (cr (runs t') i')
    obtain ⟨-, hpast', tx', -, hk', -⟩ := ((hs'.sound t' rfl (rnd (runs t') i')).mb t0 i0 w0 fp cnt hi0' h1' h0 t' i' e' l' hp' hO' hl' hel' hw').resolve_left hne'
    have hrr : rw_ k t.1 = rw_ k t'.1 := hrow.symm.trans hrow'
    have no1 (h : Old k runs t.1 (rnd (runs t) i) (cr (runs t) i) t' i') : False := (hpast l' hl' e' (.inr ⟨_, _, hO', h⟩) hw' hel').elim hi' hne'
    have no2 (h : Old k runs t'.1 (rnd (runs t') i') (cr (runs t') i') t i) : False := (hpast' l hl e (.inr ⟨_, _, hO, h⟩) hw hel).elim hi hne
    have hσ : cr (runs t') i' = cr (runs t) i := by
      rcases Nat.lt_trichotomy (cr (runs t') i') (cr (runs t) i) with h | h | h
      · exact (no1 (.inr ⟨hrr.symm, h⟩)).elim
      · exact h
      · exact (no2 (.inr ⟨hrr, h⟩)).elim
    have hct : t'.1 = t.1 := by
      by_contra hct
      have hrk : rk k t'.1 ≠ rk k t.1 := fun h' => hct (Fin.ext (by have h1 := ctaOf_self (k := k) t'.1; have h2 := ctaOf_self (k := k) t.1; rw [← h1, ← hrr, h', h2]))
      have hB := W.fresh_isB h0 l hl
      exact hs.apart _ (S.rk_lt t) _ (S.rk_lt t') hrk l ((hs.sound t rfl (rnd (runs t) i)).own t i e l hp hO hel hB hw) ((hs.sound t' hrr.symm (rnd (runs t') i')).own t' i' e' l ⟨rfl, hp'.2.1, rfl, hσ⟩ hO' (hcov l hl) hB hw')
    have hb : rnd (runs t') i' = rnd (runs t) i := by
      rcases Nat.lt_trichotomy (rnd (runs t') i') (rnd (runs t) i) with h | h | h
      · exact (no1 (.inl ⟨by rw [hct], h⟩)).elim
      · exact h
      · exact (no2 (.inl ⟨by rw [hct], h⟩)).elim
    exact hall t' i' e' l' ⟨by rw [hct], hp'.2.1, hb, hσ⟩ hO' hl' hel' hw'
  obtain ⟨l0, hl0⟩ := W.fresh_ne h0
  have cov {e : E} {tx : Int} (he : IsExp G fp tx e ∨ IsSig G fp tx e) : ∀ l ∈ fp, G.In e l := fun l hl => by rw [Exec.In, (fact he).2.1]; exact hl
  have hcause {e : E} {tx : Nat} (he : IsExp G fp tx e ∨ IsSig G fp tx e) : G.Cause w0 e := by
    obtain ⟨h1, h2, h3, h4⟩ := fact he
    have hB := W.fresh_isB h0 l0 hl0
    have hel := cov he l0 hl0
    have hobj : G.obj e = true := by rcases he with ⟨t, i, v, h⟩ | ⟨j, v, h⟩ <;> simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj, Access.signal]
    cases well P W hlen h3 hel hB with
    | par h => obtain ⟨t2, i2, hwa⟩ := W.write_at h1 hel hB h3; exact ((P.write W hwa).2.2.1 h).elim
    | data ho => rw [ho] at hobj; cases hobj
    | begun h => rcases he with ⟨t, i, v, h'⟩ | ⟨j, v, h'⟩ <;> rw [h] at h' <;> simp at h'
    | @mb t2 i2 fp' cnt' w hw hl hc hk =>
      have hfp : fp' = fp := by
        rcases hk with ⟨_, _, _, _, h', h''⟩ | ⟨-, tx', ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩⟩
        · rcases he with ⟨t, i, v, h⟩ | ⟨j, v, h⟩ <;> rw [h] at h' <;> simp at h'
          rcases h'' with h'' | h'' <;> rw [h''] at h' <;> simp at h'
        · rw [← h2]; simp [Exec.fp, h', Ev.fp]
        · rw [← h2]; simp [Exec.fp, h', Access.signal]
      subst hfp
      by_cases hne : w = w0
      · rw [← hne]; exact hc
      obtain ⟨-, tx', -, h, -⟩ := each hl0 (e := w) (by simp [Exec.In, Exec.fp, hw, Ev.fp, hl0]) (by simp [Exec.Writes, Exec.acc?, hw, Op.writes]) (not_init_own hw) hne
      rcases h with ⟨_, _, _, h⟩ | ⟨⟨_, _, h⟩, -⟩ <;> rw [hw] at h <;> simp at h
  -- one of the updates tells the bytes
  by_cases hex : ∃ (e : E) (tx : Nat), IsExp G fp tx e ∨ IsSig G fp tx e
  · obtain ⟨e1, tx1, he1⟩ := hex
    obtain ⟨g1, g2, g3, g4⟩ := fact he1
    obtain ⟨hc, tx, htx, hk, hall⟩ := each hl0 (cov he1 l0 hl0) g1 g3 g4
    have hall' : ∀ e' l', l' ∈ fp → G.In e' l' → G.Writes e' → ¬G.IsInit e' → e' ≠ w0 → IsExp G fp tx e' ∨ IsSig G fp tx e' := fun e' l' hl' h1 h2 h3 h4 => by
      obtain ⟨-, tx2, -, hk2, -⟩ := each hl' h1 h2 h3 h4
      rcases hall e' l' hl' h1 h2 h3 h4 (cov (hk2.imp_right And.left)) with ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl h
      · exact .inr h
    refine ⟨tx, ⟨List.ne_nil_of_mem hl0, ⟨t0, i0, cnt, h0, fun _ => hc⟩, ⟨by omega, by exact_mod_cast htx⟩, fun l hl e h1 h2 => ?_, fun e e' h1 h2 => ?_, fun e e' h1 h2 => ?_, fun e h1 => ?_, fun e he => hcause he⟩⟩
    · by_cases h3 : G.IsInit e
      · exact .inl h3
      by_cases h4 : e = w0
      · exact .inr (.inl h4)
      · exact .inr (.inr (hall' e l hl h2 h1 h3 h4))
    · obtain ⟨-, tx2, -, hk2, hall2⟩ := each hl0 (cov (.inl h2) l0 hl0) (fact (.inl h2)).1 (fact (.inl h2)).2.2.1 (fact (.inl h2)).2.2.2
      obtain rfl : tx2 = tx := by
        obtain ⟨_, _, _, h2⟩ := h2
        rcases hk2 with ⟨_, _, _, h⟩ | ⟨⟨_, _, h⟩, -⟩ <;> rw [h2] at h <;> simp at h; exact h.2.2.1.symm
      rcases hall2 e l0 hl0 (cov (.inl h1) l0 hl0) (fact (.inl h1)).1 (fact (.inl h1)).2.2.1 (fact (.inl h1)).2.2.2 (cov (.inl h1)) with ⟨-, h⟩ | ⟨⟨_, _, h⟩, -⟩
      · exact h h2
      · obtain ⟨_, _, _, h1⟩ := h1; rw [h1] at h; cases h
    · obtain ⟨-, tx2, -, hk2, hall2⟩ := each hl0 (cov (.inr h2) l0 hl0) (fact (.inr h2)).1 (fact (.inr h2)).2.2.1 (fact (.inr h2)).2.2.2
      obtain rfl : tx2 = tx := by
        obtain ⟨_, _, h2⟩ := h2
        rcases hk2 with ⟨_, _, _, h⟩ | ⟨⟨_, _, h⟩, -⟩ <;> rw [h2] at h <;> simp [Access.signal] at h; exact h.2.1.symm
      rcases hall2 e l0 hl0 (cov (.inr h1) l0 hl0) (fact (.inr h1)).1 (fact (.inr h1)).2.2.1 (fact (.inr h1)).2.2.2 (cov (.inr h1)) with ⟨⟨_, _, _, h⟩, -⟩ | ⟨-, h⟩
      · obtain ⟨_, _, h1⟩ := h1; rw [h1] at h; cases h
      · exact h h2
    · obtain ⟨-, tx2, -, hk2, -⟩ := each hl0 (cov (.inr h1) l0 hl0) (fact (.inr h1)).1 (fact (.inr h1)).2.2.1 (fact (.inr h1)).2.2.2
      obtain ⟨_, _, h1⟩ := h1
      rcases hk2 with ⟨_, _, _, h⟩ | ⟨⟨_, _, h⟩, h3⟩ <;> rw [h1] at h <;> simp [Access.signal] at h; omega
  · refine ⟨0, ⟨List.ne_nil_of_mem hl0, ⟨t0, i0, cnt, h0, fun ⟨e, he⟩ => (hex ⟨e, 0, he⟩).elim⟩, by norm_num, fun l hl e h1 h2 => ?_, fun e _ h => (hex ⟨e, 0, .inl h⟩).elim, fun e _ h => (hex ⟨e, 0, .inr h⟩).elim, fun e h => (hex ⟨e, 0, .inr h⟩).elim, fun e h => (hex ⟨e, 0, h⟩).elim⟩⟩
    by_cases h3 : G.IsInit e
    · exact .inl h3
    by_cases h4 : e = w0
    · exact .inr (.inl h4)
    obtain ⟨-, tx, -, h, -⟩ := each hl h2 h1 h3 h4
    exact (hex ⟨e, tx, h.imp_right And.left⟩).elim

/-- The values of an mbarrier: what an update reads lets it go on in phase 0, and all that is written there is an mbarrier's state. -/
theorem mb_values {t0 : Thread k} {i0 : Nat} {w0 : E} {fp : Fp} {cnt : MbCount} (h0 : G.ev w0 = .own t0 (t0, i0) 0 (.acc ⟨fp, .fresh cnt⟩)) :
    (∀ (e : E) (tx : Nat), IsExp G fp tx e ∨ IsSig G fp tx e → (G.rv e).phase = 0 ∧ (∃ s, G.wv e = .mbar s) ∧ ∀ a ∈ G.acc? e, a.2.defined = true) ∧
      ∀ l ∈ fp, ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ (∃ s, G.wv w = .mbar s) ∧ (w = w0 ∨ G.Reads w ∧ G.Cause w0 w) := by
  obtain ⟨tx, O⟩ := one_mb P W hlen h0
  have ha := W.adm
  have hst := O.state ha
  have h1 : ∀ (e : E) (tx' : Nat), IsExp G fp tx' e ∨ IsSig G fp tx' e → (G.rv e).phase = 0 ∧ (∃ s, G.wv e = .mbar s) ∧ ∀ a ∈ G.acc? e, a.2.defined = true := by
    intro e tx' he
    obtain ⟨l0, hl0⟩ := W.fresh_ne h0
    have hfp : G.fp e = fp := by rcases he with ⟨t, i, v, h⟩ | ⟨j, v, h⟩ <;> simp [Exec.fp, h, Ev.fp, Access.signal]
    have hw : G.Writes e := by rcases he with ⟨t, i, v, h⟩ | ⟨j, v, h⟩ <;> simp [Exec.Writes, Exec.acc?, h, Op.writes, Access.signal]
    have hwf := O.wfacts
    have htx : IsExp G fp tx e ∨ IsSig G fp tx e := by
      rcases O.all l0 hl0 e hw (by rw [Exec.In, hfp]; exact hl0) with ⟨_, _, h⟩ | rfl | h
      · rcases he with ⟨t, i, v, h'⟩ | ⟨j, v, h'⟩ <;> rw [h'] at h <;> cases h
      · rcases he with ⟨t, i, v, h'⟩ | ⟨j, v, h'⟩ <;> rw [h'] at h0 <;> simp at h0
      · exact h
    obtain ⟨g1, g2, g3⟩ := OneMb.step_first (tx := tx) O.small
    rcases htx with h | h
    · have hwv := O.wv_exp W.adm h
      have hdef (h2 : (Upd.mbStep 1 tx (G.rv e)).isSome = true) : ∀ a ∈ G.acc? e, a.2.defined = true := fun a h' => by
        obtain ⟨t, i, v, h⟩ := h
        simp [Exec.acc?, h] at h'; subst h'
        simpa [Op.defined, Upd.eval, Exec.rv, Exec.acc?, h, Op.rv?] using h2
      rcases hst.1 e h with h' | ⟨hp, h', -⟩
      · rw [h'] at hwv hdef ⊢; rw [g1] at hwv hdef
        exact ⟨rfl, ⟨_, hwv⟩, hdef rfl⟩
      · rw [h'] at hwv hdef ⊢; rw [(g3 hp).1] at hwv hdef
        exact ⟨rfl, ⟨_, hwv⟩, hdef rfl⟩
    · have hwv := O.wv_sig W.adm h
      have hdef (h2 : (Upd.mbStep 0 (-tx) (G.rv e)).isSome = true) : ∀ a ∈ G.acc? e, a.2.defined = true := fun a h' => by
        obtain ⟨j, v, h⟩ := h
        simp [Exec.acc?, h, Access.signal] at h'; subst h'
        simpa [Op.defined, Upd.eval, Exec.rv, Exec.acc?, h, Op.rv?, Access.signal] using h2
      rcases hst.2 e h with h' | ⟨h', -⟩
      · rw [h'] at hwv hdef ⊢; rw [g2] at hwv hdef
        exact ⟨rfl, ⟨_, hwv⟩, hdef rfl⟩
      · rw [h'] at hwv hdef ⊢; rw [(g3 (O.pos e h)).2] at hwv hdef
        exact ⟨rfl, ⟨_, hwv⟩, hdef rfl⟩
  refine ⟨h1, fun l hl w hw hwl => ?_⟩
  rcases O.all l hl w hw hwl with h | rfl | h
  · exact .inl h
  · exact .inr ⟨⟨_, by simp [Exec.wv, Exec.acc?, h0]; rfl⟩, .inl rfl⟩
  · exact .inr ⟨(h1 w tx h).2.1, .inr ⟨(O.xfacts h).2.1, O.cause w h⟩⟩

/-- **What a read of data reads is no object**, and what nobody wrote only in memory that is not a block's own. -/
theorem source_num (hsync : ∀ l, ¬IsB l → G.Protected l True) {w e : E} {l : Loc} (ho : G.obj e = false) (hrf : G.rf w l e) : (G.wv w).obj = false ∧ (G.wv w = .leftover → IsG l) := by
  have ha := W.adm
  obtain ⟨hw, hr, hwl, hel⟩ := ha.wf.rf_wf w l e hrf
  have hi := hr.not_init
  by_cases hB : IsB l
  · cases well P W hlen hi hel hB with
    | par h =>
      by_cases hwi : G.IsInit w
      · obtain ⟨l', v', hw'⟩ := hwi
        obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, hw'] using hwl
        obtain ⟨z, hz⟩ := init_par S h
        rw [Exec.wv, hw', W.up.initial_value hw', hz]; exact ⟨rfl, nofun⟩
      · obtain ⟨t2, i2, hwa⟩ := W.write_at hw hwl hB hwi
        exact ((P.write W hwa).2.2.1 h).elim
    | data _ _ hs => exact (hs w l hrf).imp_right fun h h' => P.inp _ (h h')
    | begun h => simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
    | mb _ _ _ hk =>
      rcases hk with ⟨_, _, _, _, h', h | h⟩ | ⟨-, _, ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩⟩
      · rw [h] at h'; simp [Exec.obj, Exec.acc?, h', Op.obj, Cond.obj] at ho
      · rw [h] at h'; simp [Exec.obj, Exec.acc?, h', Op.obj, Cond.obj] at ho
      · simp [Exec.obj, Exec.acc?, h', Op.obj, Upd.obj] at ho
      · simp [Exec.obj, Exec.acc?, h', Op.obj, Upd.obj, Access.signal] at ho
  · rcases (hsync l hB).feed hr hi ho hel hw hwl with h | h | ⟨x, hx, hxl, hwx, hne, hc⟩
    · obtain ⟨z, hz⟩ := h; rw [hz]; exact ⟨rfl, nofun⟩
    · exact absurd h (ha.not_cause_rf hrf)
    · exact (ha.no_read_overwritten hrf hx hxl (by rintro rfl; exact ha.wf.co_irrefl _ hwx) hne hc hwx).elim

omit P W hlen in
theorem protect_word (W : World k d T0 runs G n) {l : Loc} (hC : G.Counted l) (hs : G.space l = .res) : G.Protected l True ∧ ∀ e, ¬G.IsInit e → G.In e l → (∀ a ∈ G.acc? e, a.2.defined = true) ∧ G.space l ≠ .local ∧ (G.Writes e → (G.wv e).owed = false) :=
  ⟨.resource hs hC.reads hC.atomic (fun _ hl _ h => hC.defined W.up W.adm hl h) (fun _ _ hw _ hl _ => hC.owed W.up W.adm hw hl), fun _ _ hl => ⟨fun _ h => hC.defined W.up W.adm hl h, by rw [hs]; decide, fun hw => hC.owed W.up W.adm hw hl⟩⟩

omit P W hlen in
theorem protect_bar (W : World k d T0 runs G n) {c : Nat} (hc : c < k.nctas) : G.Protected (.bar c 0) True ∧ ∀ e, ¬G.IsInit e → G.In e (.bar c 0) → (∀ a ∈ G.acc? e, a.2.defined = true) ∧ G.space (.bar c 0) ≠ .local ∧ (G.Writes e → (G.wv e).owed = false) := by
  have hw := W.bar_word c hc
  have ha := W.adm
  have reads {e : E} (hi : ¬G.IsInit e) (hl : G.In e (.bar c 0)) : G.Reads e ∧ G.obj e := by
    obtain ⟨_, _, ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := hw.acc e hl hi <;>
      simp [Exec.Reads, Exec.obj, Exec.acc?, h, Op.reads, Op.obj, Upd.obj, Cond.obj]
  have hdef : ∀ {e}, ¬G.IsInit e → G.In e (.bar c 0) → ∀ op ∈ G.acc? e, op.2.defined := by
    intro e hi hl op hop
    obtain ⟨s, hs, hc⟩ := hw.rv_bar ha (reads hi hl).1 hl
    obtain ⟨_, _, ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := hw.acc e hl hi <;>
      simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq, Op.mapR] at hop <;>
      subst hop <;> simp [Exec.rv, h, Op.rv?, Exec.acc?] at hs <;> subst hs
    · rcases hc with hc | hc <;> simp [Op.defined, Upd.eval, BarState.arrive, hc]
    · simp [Op.defined, Cond.eval]
  have hsp : G.space (.bar c 0) = .res := by rw [W.up.space]; rfl
  have howe : ∀ {e}, G.Writes e → G.In e (.bar c 0) → (G.wv e).owed = false := fun h hl => by
    obtain ⟨_, hv, _⟩ := hw.wv_bar ha h hl
    rw [hv]; rfl
  exact ⟨.resource hsp (fun _ hi hl => reads hi hl) (fun _ _ hi hj hl hm => hw.atomic hl hm hi hj) hdef fun _ _ h _ hl _ => howe h hl, fun e hi hl => ⟨hdef hi hl, by rw [hsp]; decide, fun h => howe h hl⟩⟩

/-- What is no byte is a barrier's word, or untouched. -/
theorem protect_sync {l : Loc} (hB : ¬IsB l) : G.Protected l True ∧ ∀ e, ¬G.IsInit e → G.In e l → (∀ a ∈ G.acc? e, a.2.defined = true) ∧ G.space l ≠ .local ∧ (G.Writes e → (G.wv e).owed = false) := by
  by_cases hex : ∃ e, ¬G.IsInit e ∧ G.In e l
  swap
  · have no {e : E} (hi : ¬G.IsInit e) (hl : G.In e l) : False := hex ⟨e, hi, hl⟩
    refine ⟨?_, fun _ hi hl => (no hi hl).elim⟩
    exact ⟨fun _ _ _ hi _ hl _ _ => (no hi hl).elim, fun _ hi _ hl _ _ => (no hi hl).elim, fun _ _ hi _ hl => (no hi hl).elim, fun _ _ _ _ hi _ hl => (no hi hl).elim, fun _ _ hi _ hl => (no hi hl).elim, fun _ _ hr => (no hr.not_init hr.2.1).elim, fun _ _ _ _ hi hl => (no hi hl).elim⟩
  obtain ⟨e, hi, hl⟩ := hex
  rcases W.places hi hl with ⟨t, i, r, k', fp, o, he, hle, hr, h, hl'⟩ | ⟨c, w, m, rfl⟩ | ⟨t, i, j, rd, cp, sg, dst, src, m, mb, ls, ld, lm, v, v', hlt, hr, hd, e1, e2, e3, e4, hR, hc⟩
  · cases h with
    | data h =>
      exfalso
      -- a data access is of a byte
      obtain ⟨i', j, r', h0, -, hr', hx, hdd⟩ := W.own he
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      obtain ⟨T', m', c', hp, -⟩ := W.path t
      have hwh := hp.whole (words W.set t) (P.whole t) i r hr
      have low {w al m a fp'} (h1 : (env k d t).bytes w al m a = some fp') (h2 : w ≠ .sp .tmem) (h3 : l ∈ fp') : False := hB (bytes_low W.set h2 h1 l h3)
      have nomeet {m} (h3 : l ∈ ([.meet t.1 (t.2.val / 32) full m] : Fp)) : False := by simp at h3; subst h3; cases h _ hl'
      cases hwh with
      | quiet hq =>
        obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := hq
        · simp [h1] at hx
        · rw [h1] at hx
          rcases k' with _ | k'
          · have h2 := hq _ (List.mem_of_getElem? (by simpa using hx))
            cases o with
            | read s u v => 
              cases s <;> cases u <;> simp only [QuietEv] at h2
              obtain ⟨b, rfl⟩ := h2.2 l hl'; exact hB trivial
            | _ => exact h2
          · simp at hx
      | fail hf => subst hf; rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
      | bad hb =>
        cases hb with
        | off | arg => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp [StepOut.fail] at hx
        | lone => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hx <;> obtain ⟨rfl, -⟩ := hx <;> exact nomeet hl'
      | did hd hR =>
        cases hd with
        | ld hby =>
          rcases k' with _ | k'
          · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
            obtain ⟨⟨f, v⟩, h1, h2⟩ := hx; cases h2
            exact hB (elems_isB W.set hR.1 hby _ (List.of_mem_zip (List.mem_of_getElem? h1)).1 l hl')
          · simp at hx
        | st hby =>
          rcases k' with _ | k'
          · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
            obtain ⟨⟨f, v⟩, h1, h2⟩ := hx; cases h2
            exact hB (hR.2 _ hby _ (List.of_mem_zip (List.mem_of_getElem? h1)).1 l hl').1
          · simp at hx
        | atom hby | mbInit hby | expect hby => rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hx; obtain ⟨rfl, -⟩ := hx; exact low hby (by decide) hl'
        | poll hby => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hx <;> obtain ⟨rfl, -⟩ := hx <;> exact low hby (by decide) hl'
        | coll => rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hx <;> obtain ⟨rfl, -⟩ := hx <;> exact nomeet hl'
        | bar => rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hx <;> obtain ⟨rfl, -⟩ := hx <;> first | exact nomeet hl' | (simp at hl'; subst hl'; cases h _ (.head _))
        | arr => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [arrRec, meetRec, W.set.round] at hx <;> obtain ⟨rfl, -⟩ := hx <;> first | exact nomeet hl' | (simp at hl'; subst hl'; cases h _ (.head _))
        | await => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [awaitRec, meetRec, W.set.round] at hx <;> obtain ⟨rfl, -⟩ := hx <;> first | exact nomeet hl' | (simp at hl'; subst hl'; cases h _ (.head _))
        | copy => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [tileRec] at hx
        | pick | mapa => simp at hx
        | _ => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
    | meetA | meetW => simp at hl'; subst hl'; exact protect_word W (Warp.meet_counted (.unpaired W.set.dec.paired) W.later W.up _ _ _ _) (by rw [W.up.space]; rfl)
    | barA | barW => simp at hl'; subst hl'; exact protect_bar W t.1.isLt
    | arr | await => simp at hl'; subst hl'; exact protect_word W (W.round_counted _ _) (by rw [W.up.space]; rfl)
  · exact protect_word W (Warp.meet_counted (.unpaired W.set.dec.paired) W.later W.up _ _ _ _) (by rw [W.up.space]; rfl)
  · exfalso
    obtain ⟨_, _, q', _, _, _, _, _, _, h1, h2, h3, h4, h5⟩ := hd.unit (by simp [tileRec])
    obtain ⟨rfl, rfl, rfl, -⟩ := tile_inj h2
    rcases hc with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact hB (bytes_low W.set (by decide) h3 l h)
    · exact hB (bytes_low W.set (by decide) h4 l h)
    · exact hB (bytes_low W.set (by decide) h5 l h)

/-- An event of a thread is of an ordinary record. -/
theorem no_odd {e : E} {t : Thread k} {q : Thread k × Nat} {k' : Nat} {y : Ev Loc} (he : G.ev e = .own t q k' y) : y ≠ .fail ∧ ∀ r, y ≠ .issue (.tryCancel r) := by
  obtain ⟨i, j, r, rfl, hle, hr, hx, -⟩ := W.own he
  have hi : i < n t := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hr).1 (hlen t)
  obtain ⟨O, Z, rem, hs⟩ := step_at P W t (cr (runs t) i)
  rcases (hs.sound t rfl (rnd (runs t) i)).recs t i r ⟨rfl, hi, rfl, rfl⟩ hr with hq | ⟨a, ans, hd, h⟩
  · obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := hq
    · simp [h1] at hx
    · rw [h1] at hx
      rcases k' with _ | k'
      · have h2 := hq _ (List.mem_of_getElem? (by simpa using hx))
        exact ⟨fun h => by subst h; exact h2, fun r h => by subst h; exact h2⟩
      · simp at hx
  · have key : (∃ a, y = .acc a) ∨ (∃ l o ins, y = .meet l o ins) ∨ y = .issue .bulkMb := by
      have hd0 := hd
      cases hd with
      | ld | st =>
        rcases k' with _ | k'
        · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
          obtain ⟨_, _, h2⟩ := hx; exact .inl ⟨_, h2.symm⟩
        · simp at hx
      | atom | mbInit | expect | poll => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hx <;> exact .inl ⟨_, hx.symm⟩
      | coll | bar | arr | await =>
        rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, arrRec, awaitRec, barRec] at hx <;> first | exact .inl ⟨_, hx.symm⟩ | exact .inr (.inl ⟨_, _, _, hx.symm⟩)
      | copy => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [tileRec] at hx; exact .inr (.inr hx.symm)
      | pick | mapa => simp at hx
      | _ =>
        exfalso
        rcases h with h | ⟨xs, h⟩
        · simp [Act.meets] at h
        · exact h.sure hd0 rfl
    rcases key with ⟨a, rfl⟩ | ⟨l, o, ins, rfl⟩ | rfl <;> exact ⟨nofun, nofun⟩

/-- A copy writes no byte that it reads: its source is global, the rest shared. -/
theorem unit_apart {a b : E} {l : Loc} (hw : G.Writes a) (ha : ¬G.IsInit a) (hal : G.In a l) (hbl : G.In b l) (hu : G.SameUnit a b) (ho : (G.operand? b).any (· != .acc)) : False := by
  obtain ⟨j0, h1, h2⟩ := hu
  rcases W.every a with ⟨_, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨t, i, j, rd, cp, sg, dst, src, m, mb, ls, ld, lm, v, w, hlt, hr, hd, e1, e2, e3, e4, hc⟩
  · exact ha ⟨_, _, he⟩
  · simp [Exec.issueOf, he] at h1
  rcases W.every b with ⟨_, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨t', i', j', rd', cp', sg', dst', src', m', mb', ls', ld', lm', v', w', hlt', hr', hd', e1', e2', e3', e4', hc'⟩
  · simp [Exec.issueOf, he] at h2
  · simp [Exec.issueOf, he] at h2
  obtain rfl : j = j0 := by rcases hc with rfl | rfl | rfl <;> simpa [Exec.issueOf, *] using h1
  obtain rfl : j' = j := by rcases hc' with rfl | rfl | rfl <;> simpa [Exec.issueOf, *] using h2
  have e := e1.symm.trans e1'
  cases e
  have hls : l ∈ ls' := by
    rcases hc' with rfl | rfl | rfl
    · simpa [Exec.In, Exec.fp, e2', Ev.fp] using hbl
    · simp [Exec.operand?, Exec.acc?, e3', Op.operand?] at ho
    · simp [Exec.operand?, Exec.acc?, e4', Access.signal, Op.operand?] at ho
  have sh {al n a' : Nat} {fp : Fp} (hb : (env k d t).bytes (.sp .shared) al n a' = some fp) (hl : l ∈ fp) : ∃ v c o, l = .byte v (some (c, none)) o := by
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨_, -, hb⟩ := hb
    obtain ⟨q, -, hq⟩ := mapM_mem hb l hl
    rw [W.set.locate_sh] at hq
    split at hq
    · rw [shLoc] at hq
      obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hq
      split at hx <;> cases hx
      exact ⟨_, _, _, rfl⟩
    · cases hq
  have key : ∃ v c o, l = .byte v (some (c, none)) o := by
    cases hd with
    | copy _ hld hlm =>
      rcases hc with rfl | rfl | rfl
      · simp [Exec.Writes, Exec.acc?, e2, Op.writes] at hw
      · exact sh hld (by simpa [Exec.In, Exec.fp, e3, Ev.fp] using hal)
      · exact sh hlm (by simpa [Exec.In, Exec.fp, e4, Ev.fp, Access.signal] using hal)
  obtain ⟨_, _, _, rfl⟩ := key
  cases hd' with
  | copy hs =>
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, -, hs⟩ := hs
    obtain ⟨q, -, hq⟩ := mapM_mem hs _ hls
    rw [W.set.locate_gl] at hq
    obtain ⟨_, _, -, -, h⟩ := KLaunch.allocLoc_heap hq
    cases h

/-- **Nothing is wrong in a run of a planned launch.** -/
theorem not_wrong : ¬G.Wrong := by
  have ha := W.adm
  have hsync := fun l (h : ¬IsB l) => protect_sync P W hlen h
  -- what an mbarrier's update is
  have upd {e : E} {l : Loc} (hi : ¬G.IsInit e) (hl : G.In e l) (hB : IsB l) (ho : G.obj e = true ∨ (G.wv e).obj = true ∧ G.Writes e) : ∃ (t0 : Thread k) (i0 : Nat) (w0 : E) (fp : Fp) (cnt : MbCount), G.ev w0 = .own t0 (t0, i0) 0 (.acc ⟨fp, .fresh cnt⟩) ∧ l ∈ fp ∧ (e = w0 ∨ G.Cause w0 e ∧ (IsPol G fp e ∨ ∃ tx : Nat, IsExp G fp tx e ∨ IsSig G fp tx e)) := by
    cases well P W hlen hi hl hB with
    | par h h' =>
      rcases ho with ho | ⟨-, hw⟩
      · simp [Exec.obj, Exec.acc?, h', Op.obj] at ho
      · simp [Exec.Writes, Exec.acc?, h', Op.writes] at hw
    | data h1 _ _ h2 =>
      rcases ho with ho | ⟨ho, hw⟩
      · rw [h1] at ho; cases ho
      · rw [h2 hw] at ho; cases ho
    | begun he hl => exact ⟨_, _, _, _, _, he, hl, .inl rfl⟩
    | mb hw hl hc hk => exact ⟨_, _, _, _, _, hw, hl, .inr ⟨hc, hk.imp_right fun ⟨_, h⟩ => h⟩⟩
  rintro (⟨l, a, b, hw, hm, hia, hib, hal, hbl, h1, h2, h3, h4, h5⟩ | ⟨i, ho, w, l, hrf, hv, hsp⟩ | ⟨a, hu, hph, -⟩ | (⟨e, a, hacc, hd⟩ | ⟨w, w', hco, hadj, hobj, hnr⟩ | ⟨e, l, hst, hl, hsp⟩) | ⟨i1, _, _, _, _, _, _, _, _, _, _, t1, q1, _, r1, _, _, _, _, he, _⟩ | ⟨e, t, r, k', he⟩)
  · by_cases hB : IsB l
    · rcases in_order P W hlen hB hia hib hal hbl hw with h | h | h | h | h
      exacts [unit_apart P W hlen hw hia hal hbl h (h1 h), h2 h, h3 h, h4 h, h5 h]
    · rcases (hsync l hB).1.order (Exec.ne_of_conflict hw hia h1 h2) hw hm hia hib hal hbl h1 with h | h | h | h
      exacts [h2 h, h3 h, h4 h, h5 h]
  · obtain ⟨_, _, rfl⟩ | ⟨v, o, rfl⟩ := (source_num P W hlen (fun l h => (hsync l h).1) ho hrf).2 hv <;> rw [W.up.space] at hsp
    · rcases hsp with h | h <;> cases h
    · have : ((k.prog d).space (.byte v none o) = .param) ∨ (k.prog d).space (.byte v none o) = .global := by
        change (if _ then Space.param else Space.global) = _ ∨ (if _ then Space.param else Space.global) = _
        split <;> simp
      rcases this with e | e <;> rw [e] at hsp <;> rcases hsp with h | h <;> cases h
  · -- an update of an mbarrier reads its first phase
    have hoa : G.obj a = true := by
      obtain ⟨arr, tx, h⟩ | h := hu <;> unfold Exec.upd? at h <;> unfold Exec.obj <;> cases hx : G.acc? a with
      | none => simp [hx] at h
      | some x => obtain ⟨p, o⟩ := x; cases o <;> simp_all [Op.obj, Upd.obj]
    have hi : ¬G.IsInit a := by rintro ⟨_, _, h⟩; simp [Exec.obj, Exec.acc?, h] at hoa
    obtain ⟨l, hl, hB⟩ : ∃ l, G.In a l ∧ IsB l := by
      obtain ⟨x, hx⟩ : ∃ x, x ∈ G.acc? a := by
        cases h : G.acc? a with
        | none => simp [Exec.obj, h] at hoa
        | some x => exact ⟨x, rfl⟩
      rcases W.forms hi hx with ⟨-, h, -, -⟩ | ⟨⟨l, hl⟩, h⟩
      · rw [h] at hoa; cases hoa
      · exact ⟨l, hl, by by_contra hB; exact (h l hl).2 hB hu⟩
    obtain ⟨t0, i0, w0, fp, cnt, h0, hl0, rfl | ⟨hc, ⟨_, _, _, _, h, h' | h'⟩ | ⟨tx, h⟩⟩⟩ := upd hi hl hB (.inl hoa)
    · obtain ⟨arr, tx, h⟩ | h := hu <;> simp [Exec.upd?, Exec.acc?, h0] at h
    · rw [h'] at h; obtain ⟨arr, tx, hu⟩ | hu := hu <;> simp [Exec.upd?, Exec.acc?, h] at hu
    · rw [h'] at h; obtain ⟨arr, tx, hu⟩ | hu := hu <;> simp [Exec.upd?, Exec.acc?, h] at hu
    · have := ((mb_values P W hlen h0).1 a tx h).1; omega
  · -- every access is defined
    have hi : ¬G.IsInit e := by rintro ⟨_, _, h⟩; simp [Exec.acc?, h] at hacc
    have key : a.2.defined = true := by
      rcases W.forms hi hacc with ⟨-, ho, h, -⟩ | ⟨⟨l, hl⟩, -⟩
      · refine h fun hr => (ha.wf.rv_wf e hr).number fun w l hrf => ?_
        exact (source_num P W hlen (fun l h => (hsync l h).1) ho hrf).1
      by_cases hB : IsB l
      swap
      · exact ((hsync l hB).2 e hi hl).1 a hacc
      cases well P W hlen hi hl hB with
      | par h h' =>
        rcases W.forms hi hacc with ⟨-, -, h, -⟩ | ⟨-, h2⟩
        · refine h fun hr => (ha.wf.rv_wf e hr).number fun w l hrf => ?_
          exact (source_num P W hlen (fun l h => (hsync l h).1) (by simp [Exec.obj, Exec.acc?, h', Op.obj]) hrf).1
        · obtain ⟨b, rfl⟩ := h; obtain ⟨_, _, _, h⟩ := (h2 _ hl).1 trivial; cases h
      | data _ h => exact h a hacc
      | begun h => simp [Exec.acc?, h] at hacc; subst hacc; rfl
      | mb h0 hl0 hc hk =>
        obtain ⟨h1, h2⟩ := mb_values P W hlen h0
        rcases hk with ⟨t, i, k', o, h, h'⟩ | ⟨-, tx, h⟩
        · -- a wait reads the state of an mbarrier
          have hr : G.Reads e := by rcases h' with h' | h' <;> rw [h'] at h <;> simp [Exec.Reads, Exec.acc?, h, Op.reads]
          have hin : ∀ l, G.In e l → l ∈ _ := fun l hl => by have : l ∈ G.fp e := hl; rw [Exec.fp, h] at this; exact this
          obtain ⟨w, hrf⟩ := ha.wf.rf_total e l hr hl
          have mbs : ∀ w l, G.rf w l e → ∃ s, G.wv w = .mbar s := fun w l' hrf => by
            obtain ⟨g1, -, g2, g3⟩ := ha.wf.rf_wf w l' e hrf
            rcases h2 l' (hin l' g3) w g1 g2 with h3 | ⟨h3, -⟩
            · exact (ha.no_read_init hrf h3 (by simp [Exec.Writes, Exec.acc?, h0, Op.writes]) (by simp [Exec.In, Exec.fp, h0, Ev.fp]; exact hin l' g3) (not_init_own h0) (by rintro rfl; rw [h0] at h; simp at h; rcases h' with h' | h' <;> rw [h'] at h <;> simp at h) hc).elim
            · exact h3
          obtain ⟨s, hs⟩ := mbs w l hrf
          obtain ⟨w', l', h3, h4⟩ := (ha.wf.rv_wf e hr).object_source ((ha.wf.rv_wf e hr).obj_of (w := w) hrf (by rw [hs]; rfl))
          obtain ⟨s', hs'⟩ := mbs w' l' h3
          have hrv : G.rv e = .mbar s' := h4.symm.trans hs'
          rcases h' with h' | h' <;> rw [h'] at h <;> simp [Exec.acc?, h] at hacc <;> subst hacc <;> simp [Exec.rv, Exec.acc?, h, Op.rv?] at hrv <;> simp [Op.mapR, Op.defined, hrv, Cond.eval]
        · exact (h1 e tx h).2.2 a hacc
    rw [key] at hd; cases hd
  · -- what holds an object is not overwritten unread
    obtain ⟨hw, hw', l, hl, hl'⟩ := ha.wf.co_wf w w' hco
    have hne : w ≠ w' := by rintro rfl; exact ha.wf.co_irrefl _ hco
    have hi' : ¬G.IsInit w' := fun h => ha.co_cycle hco (ha.wf.co_init w' w h hw ⟨l, hl', hl⟩ hne.symm)
    by_cases hB : IsB l
    swap
    · exact (hsync l hB).1.overwrite hco hadj hobj ⟨hw', hnr⟩ hi' hl hl'
    have hi : ¬G.IsInit w := by
      rintro ⟨l', v', h⟩
      obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, h] using hl
      rw [Exec.wv, h] at hobj
      simp only [W.up.initial_value h, init_plain hB] at hobj; cases hobj
    obtain ⟨t0, i0, w0, fp, cnt, h0, hl0, hk⟩ := upd hi hl hB (.inr ⟨hobj, hw⟩)
    rcases (mb_values P W hlen h0).2 l hl0 w' hw' hl' with h | ⟨-, rfl | ⟨h, -⟩⟩
    · exact hi' h
    · rcases hk with rfl | ⟨hc, -⟩
      · exact hne rfl
      · exact ha.co_cycle hco (ha.co_of_cause hw' hw ⟨l, hl', hl⟩ hne.symm hc)
    · exact hnr h
  · by_cases hB : IsB l
    swap
    · have hi : ¬G.IsInit e := by rintro ⟨_, _, h⟩; simp [Exec.strong, Exec.scope?, h, Exec.acc?] at hst
      exact ((hsync l hB).2 e hi hl).2.1 hsp
    have hi : ¬G.IsInit e := by rintro ⟨_, _, h⟩; simp [Exec.strong, Exec.scope?, h, Exec.acc?] at hst
    have hacc : ∃ x, x ∈ G.acc? e := by
      cases h : G.acc? e with
      | some x => exact ⟨x, rfl⟩
      | none =>
        exfalso
        rw [Exec.In, Exec.fp] at hl
        cases h' : G.ev e with
        | init => exact hi ⟨_, _, h'⟩
        | unit => simp [Exec.acc?, h'] at h
        | own _ _ _ x => 
          cases x <;> simp [Exec.acc?, h'] at h <;> simp [h', Ev.fp] at hl
          subst hl
          obtain ⟨i', j', r, -, -, hr, hx, -⟩ := W.own h'
          have := (W.meet_first (i := i') (j := j') (by rw [ownAt, hr]; exact hx)).2.2
          rw [this] at hB; exact hB
    obtain ⟨x, hx⟩ := hacc
    rcases W.forms hi hx with ⟨h, -, -, -⟩ | ⟨-, h⟩
    · rw [h] at hst; cases hst
    · obtain ⟨v, c, o, rfl⟩ := (h l hl).1 hB
      rw [W.up.space] at hsp; cases hsp
  · exact (no_odd P W hlen he).2 _ rfl
  · exact (no_odd P W hlen he).1 rfl

/-- **In a run that has come to its end, other blocks' memory is reached only while they run, and nothing is owed.** -/
theorem not_faulty (hst : Stall runs n) (hex : ∀ t : Thread k, ∃ i : Nat, (runs t)[i]? = some ⟨[[.exit]], []⟩ ∧ ∀ j, j < (runs t).length → j ≤ i) : ¬G.OutsideLifetime ∧ ¬G.Leak := by
  have ha := W.adm
  have hsync := fun l (h : ¬IsB l) => protect_sync P W hlen h
  constructor
  · rintro ⟨y, l, h, hno⟩
    rcases h with ⟨hm, hl, hsp, hne⟩ | ⟨-, i, r, hii, hc⟩
    swap
    · unfold Exec.asyncOp at hc
      cases h : G.ev i with
      | own t q k' x => rw [h] at hc; cases x <;> simp at hc; subst hc; exact (no_odd P W hlen h).2 _ rfl
      | _ => rw [h] at hc; simp at hc
    apply hno
    have hi : ¬G.IsInit y := Exec.Remote.not_init ⟨hm, hl, hsp, hne⟩
    by_cases hB : IsB l
    swap
    · exact (hsync l hB).1.lifetime trivial ⟨hm, hl, hsp, hne⟩
    obtain ⟨t, i, hO, hin, hR⟩ := at_record W hlen hi hl hB
    obtain ⟨O, Z, rem, hs⟩ := step_at P W t (cr (runs t) i)
    have hS := hs.sound t rfl (rnd (runs t) i)
    have hp : InPh runs n t.1 (rnd (runs t) i) (cr (runs t) i) t i := ⟨rfl, hin, rfl, rfl⟩
    -- its place
    obtain ⟨v, c, o, rfl⟩ : ∃ v c o, l = .byte v (some (c, none)) o := by
      rw [W.up.space] at hsp
      cases l with
      | byte v p o =>
        rcases p with _ | ⟨c, _ | u⟩
        · simp only [KLaunch.prog, Vars.spaceOf] at hsp
          split at hsp <;> simp at hsp
        · exact ⟨_, _, _, rfl⟩
        · rcases hsp with h | h <;> cases h
      | heap => rcases hsp with h | h <;> cases h
      | _ => exact hB.elim
    have horg : G.originCta y = t.1 := by
      rcases hO with ⟨_, _, h⟩ | ⟨j, _, _, _, h, hj⟩
      · simp [Exec.originCta, h, Exec.ctaOf, Exec.thOf, W.cta]
      · simp [Exec.originCta, h, Exec.ctaOf, Exec.thOf, hj, W.cta]
    have hhome : G.home (.byte v (some (c, none)) o) = c := by obtain ⟨_, _, _, _, _, _, _, _, hhome, _⟩ := id W.up; rw [hhome]; rfl
    rw [horg, hhome] at hne
    have hnG : ¬(IsPar (.byte v (some (c, none)) o) ∨ Inp (.byte v (some (c, none)) o)) := by
      rintro (⟨_, h⟩ | h)
      · cases h
      · rcases P.inp _ h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    have hrem : rem = true := by
      refine hs.mine.resolve_right fun hmine => hne ?_
      have : O (rk k t.1) (.byte v (some (c, none)) o) ∨ Z (rk k t.1) (.byte v (some (c, none)) o) := by
        by_cases hw : G.Writes y
        · exact .inl (hS.own t i y _ hp hO hl hB hw)
        · exact .inr ((hS.reads t i y _ hp hO hl hB hw).resolve_left hnG).2
      have := hmine _ (S.rk_lt t) _ this v c none o rfl
      rw [this]; exact congrArg Fin.val (blk_of S (S.rw_lt t.1) rfl)
    obtain ⟨h0, hpass⟩ := hs.after hrem hst
    -- the access is a thread's own
    obtain ⟨k1, fp, op, hev, hk1, hcc⟩ : ∃ k' fp o, G.ev y = .own t (t, i) k' (.acc ⟨fp, o⟩) ∧ k' < 2 ∧ cc (runs t) i % 2 = 0 := by
      rcases hS.even t i y _ hp hO hl hB with ⟨h, -⟩ | h | ⟨⟨j, a, h⟩, hw⟩
      · exact (hnG h).elim
      · exact h
      · obtain ⟨t2, i2, hwa⟩ := W.write_at hw hl hB hi
        obtain ⟨rfl, rfl⟩ := hO.unique hwa.of.1
        have := ((P.rules W).once hwa (by intro x h'; rw [h] at h'; cases h')).2.1
        omega
    -- a thread of that block
    have hrow : ∃ u : Thread k, u.1.val = c ∧ rw_ k u.1 = rw_ k t.1 := by
      cases hR with
      | @sh _ _ r hr =>
        have := (blk S (S.rw_lt t.1) r).isLt
        simp only [blk, Nat.mod_eq_of_lt hr] at this
        exact ⟨(⟨_, this⟩, t.2), rfl, S.rw_ctaOf (S.rw_lt _)⟩
    obtain ⟨u, hu, hurow⟩ := hrow
    refine ⟨?_, ?_⟩
    · -- it had come to the barrier before
      obtain ⟨j, b, z, hj, -, hb, hall⟩ := W.round_all (W.lim hev) (m := cr (runs t) i - 1) (by omega)
      obtain ⟨i0, r, a, x, h3, h4, h5, h6, h7, hs'⟩ := hall u hurow
      refine ⟨a, ⟨_, _, _, _, h7⟩, by rw [hhome]; simp [Exec.ctaOf, Exec.thOf, h7, W.cta, hu], .inl ?_⟩
      exact Exec.BasePath.reach ((hs'.base (not_restrictedFence_acc h7) (not_restrictedFence_acc hb)).trans (W.causalPo (x := z.op) hb hev (.inl hj)).base)
    · obtain ⟨i1, hr1, hlast⟩ := hex u
      have hlt : i1 < n u := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hr1).1 (hlen u)
      obtain ⟨e, he⟩ := W.event (k' := 0) (j := 0) (x := .exit) hlt (by simp [ownAt, hr1])
      refine ⟨e, ⟨_, _, _, he⟩, by rw [hhome]; simp [Exec.ctaOf, Exec.thOf, he, W.cta, hu], .inl ?_⟩
      -- from the barrier after the step on to its end
      have hcr1 : cr (runs t) i < cr (runs u) i1 := by
        have h1 := hpass u hurow
        have h2 : cr (runs u) (n u) ≤ cr (runs u) (i1 + 1) := by
          have hle : (runs u).length ≤ i1 + 1 := by
            by_contra hn
            have := hlast (i1 + 1) (by omega); omega
          unfold cr
          rw [List.take_of_length_le hle, List.take_of_length_le (hlen u)]
        have h3 : cr (runs u) (i1 + 1) = cr (runs u) i1 := by
          rw [W.cr_eq, W.cr_eq, cc_succ hr1]; rfl
        omega
      obtain ⟨j, b, z, hj, -, hb, hall⟩ := W.round_all hlt.le hcr1
      obtain ⟨i0, r, a, x, h3, h4, h5, h6, h7, hs'⟩ := hall t hurow.symm
      have hlt : i ≤ i0 := by
        by_contra hn
        have := count_lt (p := fun r => isArr r || isAwait r) h4 (by simp [h5]) (Nat.not_le.1 hn)
        change cc _ _ < cc _ _ at this
        have := W.cr_eq (t := t) (i := i)
        omega
      have hpo : G.CausalPo b e := by
        obtain ⟨_, _, _, _, hro, _⟩ := id W.up
        exact .ordinary (Prog.po_own hro hb he (.inl hj)) (W.plain (o := z.op) hb).2.1 (by simp [Exec.tcgen05, he])
      exact Exec.BasePath.reach ((W.causalPo (y := x.op) hev h7 (by omega)).base.trans ((hs'.base (not_restrictedFence_acc h7) (not_restrictedFence_acc hb)).trans hpo.base))
  · rintro ⟨w, ho, hlast⟩
    have hw := Exec.writes_of_owed ho
    by_cases hi : G.IsInit w
    · obtain ⟨l, v, h⟩ := hi
      simp only [Exec.wv, h, W.up.initial_value h] at ho; exact Bool.false_ne_true ((k.init_owed d l).symm.trans ho)
    have hnum {z : Nat} (h : G.wv w = .num z) : False := by rw [h] at ho; cases ho
    obtain ⟨x, hx⟩ : ∃ x, x ∈ G.acc? w := by
      cases h : G.acc? w with
      | none => unfold Exec.Writes at hw; cases h' : G.ev w <;> rw [h'] at hw <;> first | exact (hi ⟨_, _, h'⟩).elim | simp [h] at hw
      | some x => exact ⟨x, rfl⟩
    rcases W.forms hi hx with ⟨-, -, -, h⟩ | ⟨⟨l, hl⟩, -⟩
    · rcases h hw with ⟨z, h⟩ | ⟨rd, j, ls, v, h, h'⟩
      · exact hnum h
      · obtain ⟨z, hz⟩ := (ha.wf.rv_wf rd (by simp [Exec.Reads, Exec.acc?, h', Op.reads])).number fun w' l hrf => by
          exact (source_num P W hlen (fun l h => (hsync l h).1) (by simp [Exec.obj, Exec.acc?, h', Op.obj]) hrf).1
        exact hnum (h.trans hz)
    by_cases hB : IsB l
    swap
    · rw [((hsync l hB).2 w hi hl).2.2 hw] at ho; cases ho
    cases well P W hlen hi hl hB with
    | par _ h => simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
    | data _ _ _ h => have := h hw; cases hv : G.wv w <;> rw [hv] at this ho <;> first | cases this; done | cases ho
    | begun h hl0 =>
      rcases (mb_values P W hlen h).2 l hl0 w hw hl with h1 | ⟨⟨s, h1⟩, -⟩
      · exact hi h1
      · rw [h1] at ho; cases ho
    | mb h hl0 =>
      rcases (mb_values P W hlen h).2 l hl0 w hw hl with h1 | ⟨⟨s, h1⟩, -⟩
      · exact hi h1
      · rw [h1] at ho; cases ho
end
end Lachesis.TopK
#print axioms Lachesis.TopK.not_faulty
