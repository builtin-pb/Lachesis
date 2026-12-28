import Kernels.GemmListener.HeldOpened
import Proofs.Kit.Cut

/-! # The barriers' bytes

What is done at a barrier's bytes is its setting up, a test, a wait, or an arrival. A barrier at which somebody waits or arrives has a word of the plan. One that is only set up and tested, as in a stall, has its word in a plan of its own, in which nobody arrives.
-/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

/-- A word whose accesses are its setting up `z`, tests, and the plan's waits and arrivals is used well. -/
theorem Held.of_word {I : Ids} [I.One] {E Wd : Type} {G : Exec I E} {P : Ring.Plan Wd E} {w : Wd} {z : E} {l : I.Loc} {done : Prop} (H : P.Rules G) (h : G.Admitted) (hw : P.Word G w z) (hn : (P.mode w).named = false)
    (hz : ¬G.IsInit z) (hzl : G.In z l) (hs : G.space l ≠ .local) (hd : ∀ op ∈ G.acc? z, op.2.defined) (h0 : ∀ e, G.IsInit e → G.In e l → (G.wv e).obj = false)
    (kinds : ∀ {e}, G.IsMemOp e → ¬G.IsInit e → G.In e l → e = z ∨ (G.SameFp e z ∧ ∃ t r j fp s q v, G.ev e = .own t r j (.acc ⟨fp, .read s (.test (.parity q)) v⟩)) ∨ P.Wait w e ∨ P.Arr w e) : Held G l done := by
  have rd {e : E} (hm : G.IsMemOp e) (hi : ¬G.IsInit e) (hl : G.In e l) : e = z ∨ Plan.Reading G z e ∧ G.obj e = true := by
    rcases kinds hm hi hl with rfl | ⟨hf, t, r, j, fp, s, q, v, he⟩ | hq | ha
    · exact .inl rfl
    · exact .inr ⟨⟨by simp [Exec.Reads, acc?, he, Op.reads], hi, .inl (by simp [Exec.obj, acc?, he, Op.obj, Cond.obj]), hf⟩, by simp [Exec.obj, acc?, he, Op.obj, Cond.obj]⟩
    · refine .inr ⟨H.waiting h hw hq, ?_⟩
      obtain ⟨m, hq⟩ := hq
      rcases H.test hq with ⟨-, h⟩ | ⟨h, -⟩
      · exact h.obj rfl
      · rw [hn] at h; cases h
    · obtain ⟨u, hu⟩ := H.modifies ha; exact .inr ⟨H.reading hw ha, hu.obj⟩
  have wr {e : E} (hi : ¬G.IsInit e) (hl : G.In e l) (hwr : G.Writes e) : e = z ∨ P.Arr w e :=
    (hw.cover e hwr ⟨l, hl, hzl⟩).resolve_left fun h => hi h.1
  have zc {e : E} (hm : G.IsMemOp e) (hi : ¬G.IsInit e) (hl : G.In e l) (hne : e ≠ z) : G.Cause z e := by
    obtain ⟨hr, -⟩ := (rd hm hi hl).resolve_left hne
    exact (hw.first e hr.reads hr.fp hi).resolve_left hz
  refine ⟨fun {a b} hne hwr hmb ha hb hla hlb _ => ?_, fun {r w'} hr hi ho hl _ _ => ?_, fun _ {e} hi hm hl op hop => ?_, fun {a b} hco _ hobj hwo hi hl hl' => ?_, fun _ _ _ _ _ _ => hs, fun _ _ {e} hwr hi hl _ => ?_⟩
  · rcases wr ha hla hwr with rfl | harr
    · exact .inr (.inl (zc hmb hb hlb hne.symm))
    · by_cases hbz : b = z
      · subst hbz; exact .inr (.inr (.inl (zc (.inr hwr) ha hla hne)))
      · obtain ⟨hr, -⟩ := (rd hmb hb hlb).resolve_left hbz
        exact .inl (hw.atomic a harr b hr.reads hr.fp hb)
  · rcases rd (.inl hr) hi hl with rfl | ⟨-, h⟩
    · exact (hw.fresh hr).elim
    · rw [h] at ho; cases ho
  · rcases kinds hm hi hl with rfl | ⟨hf, t, r, j, fp, s, q, v, he⟩ | hq | ⟨m, p, ha⟩
    · exact hd op hop
    · exact H.test_defined h hw hn hf he op hop
    · obtain ⟨_, hq⟩ := H.returns h hq; exact hq.defined op hop
    · exact ((H.good h e).arr ha).defined op hop
  · by_cases hia : G.IsInit a
    · rw [h0 a hia hl] at hobj; cases hobj
    obtain rfl : b = z := (rd (.inr hwo.1) hi hl').resolve_right fun h => hwo.2 h.1.reads
    rcases wr hia hl (h.wf.co_wf _ _ hco).1 with rfl | harr
    · exact h.wf.co_irrefl _ hco
    · exact h.co_cycle hco (hw.init_co H h harr)
  · have st (m : Nat) (S : Finset Nat) : ((P.mode w).state m S).owed = false := by cases P.mode w <;> rfl
    rcases wr hi hl hwr with rfl | ⟨m, p, ha⟩
    · rw [hw.value]; exact st _ _
    · obtain ⟨m', S, hh⟩ := ((H.good h e).arr ha).history
      rw [hh.value]; exact st _ _

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j c o p : Nat} {x : Entry} {e e' z : E}

/-- What an access at the barrier at `o` of block `c` is. -/
inductive Kind (W : World k d E) (c o : Nat) (e : E) : Prop
  | set_ {t i x j n} (hc : (t.1 : Nat) = c) (D : W.Do t i x j (.acc ⟨mb c o, .fresh n⟩) e)
  | test {t i x j s q v} (hc : (t.1 : Nat) = c) (D : W.Do t i x j (.acc ⟨mb c o, .read s (.test (.parity q)) v⟩) e) (hx : 362 < x.i) (ho : o < 344)
  | wait {w m} (hw : w.place = mb c o) (h : W.bars.wait w m e)
  | arr {w m p} (hw : w.place = mb c o) (hf : W.H.fp e = mb c o) (h : W.bars.arr w m p e)

theorem Right.kind (R : W.Right) (hm : W.H.IsMemOp e) (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p)) (hp : p < 352) (ho : o % 8 = 0 ∧ o ≤ p ∧ p < o + 8) : Kind W c o e := by
  -- the barrier of an access at the byte is the one at `o`
  have at_ {c' o' : Nat} (h : sm c p ∈ mb c' o') (h8 : o' % 8 = 0) : c' = c ∧ o' = o := by
    obtain ⟨rfl, h1, h2⟩ := sm_mem.1 h; exact ⟨rfl, by omega⟩
  have far {c' o' n : Nat} (h : sm c p ∈ by_ c' o' n) (h' : 352 ≤ o') : False := by have := (sm_mem.1 h).2.1; omega
  have no {l' : Loc} (h : sm c p ∈ [l']) (h' : ∀ o, l' ≠ sm c o) : False := h' _ (List.mem_singleton.1 h).symm
  have nsm {v b : _} (h : sm c p = .byte v none b) : False := by rw [sm_eq] at h; injection h with _ h; cases h
  have ng (h : Given k d (sm c p)) : False := by obtain ⟨⟨_, _, h⟩, -⟩ := h; rw [sm_eq] at h; cases h
  have upd {t : Thread k} {r o' : Nat} {b : W.H.mbUpdate e} (hf : W.H.fp e = mb (bl k t.1 r) o') (h8 : o' % 8 = 0) : Kind W c o e := by
    obtain ⟨w, m, p', h1, h2⟩ := R.update b
    have hl : sm c p ∈ mb (bl k t.1 r) o' := hf ▸ hl
    obtain ⟨h3, rfl⟩ := at_ hl h8
    rw [h3] at hf
    exact .arr (h1.trans hf) hf h2
  cases he : W.H.ev e with
  | init l v => exact (hi ⟨_, _, he⟩).elim
  | own t r j y =>
    have hl0 : sm c p ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    cases y with
    | acc b =>
      have hl' : sm c p ∈ b.fp := hl0
      rcases R.acc he with ⟨i, x, -, D, ha⟩ | ⟨-, -, hq | hq⟩
      · have hs := R.sit D
        unfold World.Sit at hs
        generalize hx : x.act = a at ha hs
        cases ha
        case init n hn =>
          subst hn
          obtain ⟨q, rfl, -⟩ := hs
          obtain ⟨h1, rfl⟩ := at_ hl' (by omega)
          rw [h1] at D
          exact .set_ h1 D
        case test => obtain ⟨h1, rfl⟩ := at_ hl' hs.2.1.1; rw [h1] at D; exact .test h1 D hs.1 hs.2.1.2
        case query => obtain ⟨h1, rfl⟩ := at_ hl' hs.2.1; rw [h1] at D; exact .test h1 D hs.1 hs.2.2
        case wait =>
          obtain ⟨w, m, h2, h3⟩ := hs.2.2 D
          obtain ⟨h1, rfl⟩ := at_ hl' hs.2.1.1
          exact .wait (by rw [h2, h1]) h3
        case arrive => exact upd (b := .inl ⟨_, _, by rw [Exec.upd?, acc?, he]; rfl⟩) (by simp [Exec.fp, he, Ev.fp]; rfl) hs.1.2.1
        case cells h _ _ => obtain ⟨_, _, _, -, h⟩ := h _ hl'; rw [sm_eq] at h; cases h
        case scale hf _ => exact (ng (hf.2 _ hl')).elim
        case ptrPut | ptr => exact (far hl' (by decide)).elim
        case answer => exact (far hl' (by unfold respAt; omega)).elim
        case stage => exact (far hl' (by unfold scaleAt; omega)).elim
        case cols => exact (far hl' (by unfold scaleAt; omega)).elim
        case put => exact (far hl' (by simp only at hs; omega)).elim
        all_goals exact (no hl' fun _ h => by rw [sm_eq] at h; cases h).elim
      · obtain ⟨_, h⟩ := hq _ hl'; exact (nsm h).elim
      · exact (ng (hq _ hl')).elim
    | meet => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, he] at hm
    | _ => cases hl0
  | unit i0 b =>
    obtain ⟨t, i, x, o1, b0, f, D, ha, rfl, -⟩ := R.unit he
    have hl' : sm c p ∈ b0.fp := by simpa [Exec.In, Exec.fp, he] using hl
    have hs := R.sit D
    unfold World.Sit at hs
    generalize x.act = a at ha hs
    cases ha
    case tcld hq => obtain rfl := List.mem_singleton.1 hl'; unfold ldCells at hq; obtain ⟨_, -, h⟩ := List.mem_map.1 hq; rw [sm_eq] at h; cases h
    case loadS hf => exact (ng (hf _ hl')).elim
    case storeW hg =>
      obtain ⟨_, -, _, -, _, -, h⟩ := hg _ hl'
      unfold Arr.at at h; split at h
      · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; rw [sm_eq] at h; cases h
      · cases h
    case loadW hr hg => exact (far (hg _ hl') (by have := (hs _ hr).1.2.1; omega)).elim
    case loadZ hr hg => exact (far (hg _ hl') (by have := (hs _ hr).1.2.1; omega)).elim
    case storeS hf => exact (far (hf _ hl') (by unfold bufAt; omega)).elim
    case mmaS hf => exact ((hf _ hl').elim (far · (by unfold rowsAt; omega)) (far · (by unfold colsAt; omega))).elim
    case mmaA | mmaW => obtain ⟨_, -, _, -, h⟩ := mem_acc.1 hl'; rw [sm_eq] at h; cases h
    case askW => exact (far hl' (by unfold respAt; omega)).elim
    case askE => exact upd (b := .inl ⟨_, _, by rw [Exec.upd?, acc?, he]; rfl⟩) (by simp [Exec.fp, he]; rfl) (by unfold ansAt; omega)
    case loadE hr => exact upd (b := .inl ⟨_, _, by rw [Exec.upd?, acc?, he]; rfl⟩) (by simp [Exec.fp, he]; rfl) (hs _ hr).1.2.2.2.1
    case commit => exact upd (b := .inl ⟨_, _, by rw [Exec.upd?, acc?, he]; rfl⟩) (by simp [Exec.fp, he]; rfl) hs.1.1
/-- A barrier's bytes tell which it is. -/
theorem place_inj {w w' : Wd} (hw : w.Ok k) (hw' : w'.Ok k) (h : w.place = mb c o) (h' : w'.place = mb c o) : w = w' := by
  cases w <;> first | exact (by_bar h.symm).elim | (
    obtain ⟨rfl, e⟩ := mb_inj h
    cases w' <;> first | exact (by_bar h'.symm).elim | (
      obtain ⟨rfl, e'⟩ := mb_inj h'
      simp only [Wd.Ok, fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] at hw hw' e e'
      first | rfl | (congr 1; omega) | (exfalso; omega)))

theorem named_place {w : Wd} (h : w.place = mb c o) : (w.mode k).named = false := by
  cases w <;> first | rfl | exact (by_bar h.symm).elim

theorem bars_fp {w : Wd} (h : W.bars.Arr w e ∨ W.bars.Wait w e) : W.H.fp e = w.place := by
  rcases h with ⟨m, p, -, -, t, i, x, i0, -, h⟩ | ⟨m, -, t, i, x, j, s, cd, v, D, -⟩
  · cases h with
    | own D => simp [Exec.fp, D.ev, Ev.fp]
    | unit D he => simp [Exec.fp, he, Access.signal]
  · simp [Exec.fp, D.ev, Ev.fp]

/-- A plan of one barrier at which nobody arrives and nobody waits. -/
def unused (E : Type) (n : MbCount) : Ring.Plan PUnit E := ⟨fun _ => .ring n.1 [], fun _ _ _ _ => False, fun _ _ _ => False⟩
theorem unused_rules (W : World k d E) (n : MbCount) : (unused E n).Rules W.H where
  finite := Prog.ExecutesUpTo.finite_noninitial W.he
  valid _ := ⟨n.2.1, nofun, by simp⟩
  word _ h := by obtain ⟨_, ⟨_, _, h⟩ | ⟨_, h⟩⟩ := h <;> exact h.elim
  bounds h := h.elim
  unique h := h.elim
  seat h := h.elim
  update h := h.elim
  test h := h.elim
  reuse h := h.elim
  floor h := h.elim

end World

open World in
theorem held_words {E : Type} {W : World k d E} {c p : Nat} (R : W.Right) (hc : c < k.nctas) (hp : p < 352) : Held W.H (sm c p) W.Done := by
  have hsp : W.H.space (sm c p) = .shared := by rw [(W.place_space _).1, sm_eq]; rfl
  have h0 : ∀ e, W.H.IsInit e → W.H.In e (sm c p) → (W.H.wv e).obj = false := fun e hi hl => by rw [W.init_val hi hl, sm_eq]; rfl
  obtain ⟨o, ho⟩ : ∃ o, o = 8 * (p / 8) := ⟨_, rfl⟩
  have kind {e : E} {p' : Nat} (hp' : o ≤ p' ∧ p' < o + 8) (hm : W.H.IsMemOp e) (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p')) : Kind W c o e := R.kind hm hi hl (by omega) (by omega)
  have hpo : o ≤ p ∧ p < o + 8 := by omega
  have fresh {t : Thread k} {i j : Nat} {x : Entry} {n : MbCount} {e : E} (D : W.Do t i x j (.acc ⟨mb c o, .fresh n⟩) e) : W.H.fp e = mb c o ∧ W.H.Writes e ∧ ¬W.H.Reads e ∧ (∀ op ∈ W.H.acc? e, op.2.defined) ∧ W.H.wv e = .mbar (MbState.fresh n.1) := by
    have he := D.ev
    exact ⟨by simp [Exec.fp, he, Ev.fp], by simp [Exec.Writes, acc?, he, Op.writes], by simp [Exec.Reads, acc?, he, Op.reads], by intro op hop; simp [acc?, he, Op.mapR] at hop; subst hop; rfl, by simp [Exec.wv, acc?, he, Op.mapR]⟩
  by_cases hact : ∃ w, w.place = mb c o ∧ W.bars.Active w
  · -- somebody waits there, or arrives
    obtain ⟨w, hpl, hact⟩ := hact
    have H := W.rules R
    obtain ⟨z, hz⟩ := H.word w hact
    have ok {w : Wd} (h : W.bars.Active w) : w.Ok k := by obtain ⟨_, ⟨_, _, h⟩ | ⟨_, h⟩⟩ := h <;> exact h.1
    have same {w' : Wd} (h : w'.place = mb c o) (ha : W.bars.Active w') : w' = w := place_inj (ok ha) (ok hact) h hpl
    have hfz (l : Loc) : W.H.In z l ↔ l ∈ mb c o := by
      rw [← hpl]
      obtain ⟨e0, h⟩ := hact
      rw [← bars_fp h]
      exact (h.elim (hz.arr e0) (hz.wait e0) l).symm
    have inz {p' : Nat} (hp' : o ≤ p' ∧ p' < o + 8) : W.H.In z (sm c p') := (hfz _).2 (mem_by.2 ⟨p', rfl, hp'⟩)
    have hiz : ¬W.H.IsInit z := by
      rintro ⟨l, v, he⟩
      have h1 := inz ⟨le_rfl, by omega⟩; have h2 := inz (p' := o + 1) ⟨by omega, by omega⟩
      simp only [Exec.In, Exec.fp, he, List.mem_singleton] at h1 h2
      have := (sm_inj (h1.trans h2.symm)).2; omega
    have ra {e : E} (h : W.bars.Arr w e) : W.H.Reads e := let ⟨_, h⟩ := H.modifies h; h.reads
    refine .of_word H W.ha hz (named_place hpl) hiz (inz hpo) (by rw [hsp]; nofun) ?_ h0 fun {e} hm hi hl => ?_
    · cases kind hpo (.inr hz.writes) hiz (inz hpo) with
      | set_ _ D => exact (fresh D).2.2.2.1
      | test _ D => exact (hz.fresh (by simp [Exec.Reads, acc?, D.ev, Op.reads])).elim
      | wait h h' => obtain ⟨_, h⟩ := H.returns W.ha ⟨_, h'⟩; exact (hz.fresh h.reads).elim
      | arr h _ h' => obtain ⟨_, h⟩ := H.modifies ⟨_, _, h'⟩; exact (hz.fresh h.reads).elim
    · cases kind hpo hm hi hl with
      | set_ _ D => exact .inl (((hz.cover e (fresh D).2.1 ⟨_, hl, inz hpo⟩).resolve_left fun h => hi h.1).resolve_right fun h => (fresh D).2.2.1 (ra h))
      | test _ D => exact .inr (.inl ⟨fun l => by rw [hfz]; simp [Exec.In, Exec.fp, D.ev, Ev.fp], _, _, _, _, _, _, _, D.ev⟩)
      | wait h h' => obtain rfl := same h ⟨e, .inr ⟨_, h'⟩⟩; exact .inr (.inr (.inl ⟨_, h'⟩))
      | arr h _ h' => obtain rfl := same h ⟨e, .inl ⟨_, _, h'⟩⟩; exact .inr (.inr (.inr ⟨_, _, h'⟩))
  -- nobody does
  by_cases hex : ∃ e, W.H.IsMemOp e ∧ ¬W.H.IsInit e ∧ W.H.In e (sm c p)
  · have setUp {t : Thread k} {i j : Nat} {x : Entry} {s : Strength Rd} {q : Bool} {v : Val} {e : E} (ht : (t.1 : Nat) = c) (D : W.Do t i x j (.acc ⟨mb c o, .read s (.test (.parity q)) v⟩) e) (hx : 362 < x.i) (h : o < 344) :
        ∃ (u : Thread k) (iz : Nat) (xz : Entry) (n : MbCount) (z : E), (u.1 : Nat) = c ∧ W.Do u iz xz 0 (.acc ⟨mb u.1 o, .fresh n⟩) z ∧ W.H.Cause z e := by
      have := R.opened D hx (c := c) (q := p / 8) (by omega) hc (by rw [← ht]; rfl) nofun (by simp [tcgen05, D.ev])
      rwa [← ho] at this
    obtain ⟨u, iz, xz, jz, n, z, hu, Dz⟩ : ∃ (u : Thread k) (iz : Nat) (xz : Entry) (jz : Nat) (n : MbCount) (z : E), (u.1 : Nat) = c ∧ W.Do u iz xz jz (.acc ⟨mb c o, .fresh n⟩) z := by
      obtain ⟨e, hm, hi, hl⟩ := hex
      cases kind hpo hm hi hl with
      | set_ h D => exact ⟨_, _, _, _, _, _, h, D⟩
      | test h D hx h' => obtain ⟨u, iz, xz, n, z, h1, h2, -⟩ := setUp h D hx h'; exact ⟨u, iz, xz, 0, n, z, h1, h1 ▸ h2⟩
      | wait h h' => exact (hact ⟨_, h, e, .inr ⟨_, h'⟩⟩).elim
      | arr h _ h' => exact (hact ⟨_, h, e, .inl ⟨_, _, h'⟩⟩).elim
    have one {t : Thread k} {i j : Nat} {x : Entry} {n' : MbCount} {a : E} (h : (t.1 : Nat) = c) (D : W.Do t i x j (.acc ⟨mb t.1 o, .fresh n'⟩) a) : a = z := R.set_once (Fin.ext (h.trans hu.symm)) (by omega) D (hu ▸ Dz)
    obtain ⟨f1, f2, f3, f4, f5⟩ := fresh Dz
    have hiz : ¬W.H.IsInit z := not_init_own Dz.ev
    have inz {l : Loc} : W.H.In z l ↔ l ∈ mb c o := by rw [Exec.In, f1]
    have hzp : W.H.In z (sm c p) := inz.2 (mem_by.2 ⟨p, rfl, hpo⟩)
    have hw : (unused E n).Word W.H () z := by
      refine ⟨⟨_, hzp⟩, f2, f3, ?_, fun a hwa ⟨l, hla, hlz⟩ => ?_, fun b hr hf hi => .inr ?_, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩
      · rw [f5]; simp [unused, Mode.state, Mode.came, Mode.debt, Mode.brought, MbState.fresh]
      · by_cases hi : W.H.IsInit a
        · exact .inl ⟨hi, hiz⟩
        obtain ⟨p', rfl, hp'⟩ := mem_by.1 (inz.1 hlz)
        cases kind hp' (.inr hwa) hi hla with
        | set_ h D => exact .inr (.inl (one h (h ▸ D)))
        | test _ D => simp [Exec.Writes, acc?, D.ev, Op.writes] at hwa
        | wait h h' => exact (hact ⟨_, h, a, .inr ⟨_, h'⟩⟩).elim
        | arr h _ h' => exact (hact ⟨_, h, a, .inl ⟨_, _, h'⟩⟩).elim
      · cases kind hpo (.inl hr) hi ((hf _).2 hzp) with
        | set_ h D => exact ((fresh D).2.2.1 hr).elim
        | test h D hx h' =>
          obtain ⟨u', iz', xz', n', z', h1, h2, h3⟩ := setUp h D hx h'
          exact one h1 h2 ▸ h3
        | wait h h' => exact (hact ⟨_, h, b, .inr ⟨_, h'⟩⟩).elim
        | arr h _ h' => exact (hact ⟨_, h, b, .inl ⟨_, _, h'⟩⟩).elim
      · obtain ⟨_, _, h⟩ := h; exact h.elim
      · obtain ⟨_, h⟩ := h; exact h.elim
      · obtain ⟨_, _, h⟩ := h; exact h.elim
    refine .of_word (unused_rules W n) W.ha hw rfl hiz hzp (by rw [hsp]; nofun) f4 h0 fun {e} hm hi hl => ?_
    cases kind hpo hm hi hl with
    | set_ h D => exact .inl (one h (h ▸ D))
    | test _ D => exact .inr (.inl ⟨fun l => by rw [inz]; simp [Exec.In, Exec.fp, D.ev, Ev.fp], _, _, _, _, _, _, _, D.ev⟩)
    | wait h h' => exact (hact ⟨_, h, e, .inr ⟨_, h'⟩⟩).elim
    | arr h _ h' => exact (hact ⟨_, h, e, .inl ⟨_, _, h'⟩⟩).elim
  · push Not at hex
    exact ⟨fun _ hw _ hi _ hl _ _ => (hex _ (.inr hw) hi hl).elim, fun hr hi _ hl _ _ => (hex _ (.inl hr) hi hl).elim, fun _ _ hi hm hl => (hex _ hm hi hl).elim, fun _ _ _ hw hi _ hl => hex _ (.inr hw.1) hi hl, fun _ _ hi hm hl => (hex _ hm hi hl).elim, fun _ _ _ hw hi hl => (hex _ (.inr hw) hi hl).elim⟩
end Lachesis.GemmListener
