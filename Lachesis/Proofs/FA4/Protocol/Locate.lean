import Proofs.FA4.Protocol.Cover
import Proofs.Kit.Protocol.Window

/-!
# Inverting a byte of a protocol access

The CTA and word are recovered from any one byte. This separates the one
initialization from the reads and updates of the object, including a test
whose blocking wait is absent from a restricted execution.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {s : Site} {n b m j : Nat} {a q z : E}
  {c : Fin ℓ.nctas} {w : Word} {l : Loc} {keep : Word → Prop}

structure Context (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  block : ℓ.nthreads = 512
  trace : Trace d f
  cut : Prefix (ℓ.prog d) runs G
  admitted : G.Admitted

def Fresh (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Fin ℓ.nctas)
    (b : Nat) (a : E) : Prop :=
  ∃ t : Thread ℓ, ∃ p n, t.1 = c ∧ Label f t p (.init b n) ∧ At f G t p 0 a

inductive Touch (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Fin ℓ.nctas)
    (w : Word) (a : E) : Prop
  | update {t : Thread ℓ} {p : Point} {s : Site} {m j : Nat} (hc : t.1 = c) (hl : Label f t p s) (hs : s.sends = some (w,m,j)) (ha : SendAt f G t p s a)
  | wait {t : Thread ℓ} {p : Point} {s : Site} {m : Nat} (hc : t.1 = c) (hl : Label f t p s) (hs : s.returns = some (w,m)) (ha : WaitAt f G t p s a)
  | test {t : Thread ℓ} {p : Point} {b m : Nat} (hc : t.1 = c) (hl : Label f t p (.wait b m)) (hw : .mb b = w) (ha : At f G t p 0 a)

theorem Fresh.event (hz : Fresh f G c b z) (h : Context d f G) :
    ∃ t : Thread ℓ, ∃ i, ∃ n : MbCount, n.val = Word.count b ∧
      G.ev z = .own t (t,i) 0 (.acc ⟨mbFp c.val b,.fresh n⟩) := by
  obtain ⟨t,p,_,rfl,hl,ha⟩ := hz
  obtain ⟨i,r,hr,hp,hrec⟩ := h.trace.record ha.reached hl
  obtain ⟨n,he,rfl⟩ := hrec
  exact ⟨t,i,n,he.trans hl.shape.2,ha.single h.cut.events hr hp rfl⟩

theorem Fresh.valid (hz : Fresh f G c b z) : (Word.mb b).Valid := by
  obtain ⟨_,_,_,_,hl,_⟩ := hz
  exact hl.shape.1

theorem Fresh.fp (hz : Fresh f G c b z) (h : Context d f G) :
    G.fp z = (Word.mb b).fp c.val := by
  obtain ⟨_,_,_,_,he⟩ := hz.event h
  simp [Exec.fp,he,Ev.fp,Word.fp]

theorem Fresh.no_read (hz : Fresh f G c b z) (h : Context d f G) : ¬G.Reads z := by
  obtain ⟨_,_,_,_,he⟩ := hz.event h
  simp [Exec.Reads,Exec.acc?,he,Op.reads]

theorem test_event (hl : Label f t p (.wait b m)) (ha : At f G t p 0 a)
    (h : Context d f G) :
    ∃ i v, G.ev a = .own t (t,i) 0 (.acc ⟨mbFp t.1.val b,
      .read (.strong .relaxed .cta) (.test (.parity (m%2 == 0))) v⟩) := by
  obtain ⟨i,r,hr,hp,hrec⟩ := h.trace.record ha.reached hl
  obtain ⟨v,_,rfl⟩ := hrec
  have he := ha.single h.cut.events hr hp (by rfl)
  exact ⟨i,v,by simpa only [parity_odd] using he⟩

theorem Touch.valid (ha : Touch f G c w a) : w.Valid := by
  cases ha with
  | update _ hl hs _ => exact (Site.send_shape hl.shape hs).1 ▸ hl.shape.1
  | wait _ hl hs _ => exact (Site.wait_word hs) ▸ hl.shape.1
  | test _ hl hw _ => exact hw ▸ hl.shape.1

theorem Touch.info (ha : Touch f G c w a) (h : Context d f G) :
    OnWord G c.val w a ∧ G.obj a ∧ ¬G.IsInit a ∧
      (G.Writes a → keep w → (plan f G keep).Arr (c,w) a) := by
  cases ha with
  | update hc hl hs ha =>
    subst c
    obtain ⟨hw,hu⟩ := ha.update h.trace h.cut.events hl hs
    have hm := hu.modifies (Mode.upd_obj ..)
    exact ⟨hw,hm.obj,hm.ni,fun _ hk => ⟨_,_,hk,_,_,_,rfl,hl,hs,ha⟩⟩
  | @wait t p s m hc hl hs ha =>
    subst c
    obtain ⟨hw,hu⟩ := wait_info (keep := fun _ => True) (m := m) (w := w) (c := t.1)
      (q := a) h.trace h.cut h.admitted ⟨trivial,t,p,s,rfl,hl,hs,ha⟩
    rcases hu with ⟨_,hq⟩ | ⟨_,_,_,_,_,_,_,hq⟩
    all_goals
      have hr := hq.returns h.admitted
      obtain ⟨_,_,_,_,_,_,he⟩ := hq
      exact ⟨hw,by simp [Exec.obj,Exec.acc?,he,Op.obj,Cond.obj],hr.ni,fun h => (hr.readOnly h).elim⟩
  | test hc hl hw ha =>
    subst c w
    obtain ⟨_,_,he⟩ := test_event hl ha h
    exact ⟨.own h.cut.events he rfl,by simp [Exec.obj,Exec.acc?,he,Op.obj,Cond.obj],
      Exec.not_init_own he,fun h => by simp [Exec.Writes,Exec.acc?,he,Op.writes] at h⟩

/-- A touch of a word is ordinary: an update, a return or a test of it (`Update.plain`, `Return.plain`). -/
theorem Touch.plain (ha : Touch f G c w a) (h : Context d f G) : G.tcgen05 a = false := by
  cases ha with
  | update hc hl hs ha =>
    subst c
    exact (ha.update h.trace h.cut.events hl hs).2.plain
  | @wait t p s m hc hl hs ha =>
    subst c
    obtain ⟨_,hu⟩ := wait_info (keep := fun _ => True) (m := m) (w := w) (c := t.1)
      (q := a) h.trace h.cut h.admitted ⟨trivial,t,p,s,rfl,hl,hs,ha⟩
    rcases hu with ⟨_,hq⟩ | ⟨_,_,_,_,_,_,_,hq⟩ <;> exact (hq.returns h.admitted).plain
  | test hc hl hw ha =>
    subst c w
    obtain ⟨_,_,he⟩ := test_event hl ha h
    simp [Exec.tcgen05,he]

theorem Touch.onWord (ha : Touch f G c w a) (h : Context d f G) : OnWord G c.val w a :=
  (ha.info (keep := fun _ => True) h).1

theorem Context.locate (h : Context d f G) (hi : ¬G.IsInit a) (ha : G.In a l) (hl : ¬OffWord l) :
    ∃ (c : Fin ℓ.nctas) (w : Word), l ∈ w.fp c.val ∧ (Touch f G c w a ∨ ∃ b, w = .mb b ∧ Fresh f G c b a) := by
  have touch : ∀ {c : Fin ℓ.nctas} {w : Word}, Touch f G c w a → l ∈ w.fp c.val := by
    intro c w ht
    rw [← (ht.onWord h).fp]; exact ha
  cases h.trace.project h.cut.events a with
  | initial hx => exact (hi hx).elim
  | outside off _ => exact (hl (off l ha)).elim
  | fresh hl ha' =>
    have hz : Fresh f G _ _ a := ⟨_,_,_,rfl,hl,ha'⟩
    exact ⟨_,_,by rw [← hz.fp h]; exact ha,.inr ⟨_,rfl,hz⟩⟩
  | update hl hs ha' =>
    have ht : Touch f G _ _ a := .update rfl hl hs ha'
    exact ⟨_,_,touch ht,.inl ht⟩
  | wait hl hs ha' =>
    have ht : Touch f G _ _ a := .wait rfl hl hs ha'
    exact ⟨_,_,touch ht,.inl ht⟩
  | test hl ha' =>
    have ht : Touch f G _ _ a := .test rfl hl rfl ha'
    exact ⟨_,_,touch ht,.inl ht⟩

theorem Context.at_byte (h : Context d f G) (hw : w.Valid) (hl : l ∈ w.fp c.val)
    (hi : ¬G.IsInit a) (ha : G.In a l) :
    Touch f G c w a ∨ ∃ b, w = .mb b ∧ Fresh f G c b a := by
  obtain ⟨c',w',hl',ht⟩ := h.locate hi ha (Word.protected_loc hw hl)
  have hv : w'.Valid := ht.elim (·.valid) fun ⟨_,he,hz⟩ => he.symm ▸ hz.valid
  obtain ⟨hc,rfl⟩ := Word.inject hw hv hl hl'
  cases Fin.ext hc
  exact ht

end Lachesis.FA4.Protocol
