import Kernels.FA4Backward.Post.SafeEight
import Kernels.FA4Backward.Pre.SafeAnswer

/-! # Answering a converter's CTA wait

Use the arrival count of the admitted restriction, as in
Router.Sync.BarAnswer. No condition is imposed on the continuation
of a pending instruction. The two words each have one phase. -/

namespace Lachesis.Backward.Post
open Front Setup Script Exec

variable {S : Launches} {D : Setup S} {x : Grad} {H : History S}
    {t : S.Thread} {m : Nat} {σ : Stall S}

abbrev ctaWord (t : S.Thread) (x : Grad) (m : Nat) : Place :=
  (some t.1.val,.bar (block t) (barSpec x m).2.1)

theorem Active.word (h : Active D x t) (ok : H.Sound)
    (slot : m = 1 ∨ x = .q ∧ m = 2) :
    H.X.BarWord (ctaWord t x m) (t.1.val,block t) (barSpec x m).2.2 128
      (fun _ => 1) (fun _ => 0) := by
  rcases slot with rfl|⟨rfl,rfl⟩
  · cases x with
    | q => exact Barrier.counted_eight h ok
    | k | v => exact Barrier.counted h (Barrier.in_history h ok)
  exact Barrier.counted h (Barrier.in_history h ok)

def Posted (H : History S) (x : Grad) (t : S.Thread) (m : Nat) : Prop :=
  ∃ a, H.X.Arrives (ctaWord t x m) (barSpec x m).2.2 128 1 t a

def CtaWait (σ : Stall S) (x : Grad) (t : S.Thread) (m : Nat) : Prop :=
  (m = 1 ∨ x = .q ∧ m = 2) ∧ Posted σ.H x t m ∧ ∃ b i v,
    σ.X.Blocked σ.D σ.G b ∧ σ.X.ev b = .own t (t,i) 3
      (.acc ⟨[ctaWord t x m],.read (.strong .acquire .cta) (.wait (.past 0)) v⟩)

theorem CtaWait.answer (h : Active D x t) (wait : CtaWait σ x t m)
    (all : ∀ u : S.Thread, u.1.val = t.1.val → block u = block t → Posted σ.H x u m) :
    False := by
  classical
  obtain ⟨slot,_,b,i,v,blocked,ev⟩ := wait
  have hw := h.word σ.sound slot
  have ctaId (u : S.Thread) : σ.H.X.cta u = (u.1.val,block u) := by
    obtain ⟨_,_,_,_,_,hc,_⟩ := σ.H.graph
    rw [hc]; rfl
  have done (u : S.Thread) (hc : σ.H.X.cta u = (t.1.val,block t)) :
      ∃ a, σ.H.X.Arrives (ctaWord t x m) (barSpec x m).2.2 128 1 u a ∧ (0 : Nat) = 0 := by
    rw [ctaId] at hc
    obtain ⟨hk,hb⟩ := Prod.mk.inj hc
    obtain ⟨a,arr⟩ := all u hk hb
    have eq : ctaWord u x m = ctaWord t x m := by rw [ctaWord,ctaWord,hk,hb]
    rw [eq] at arr
    exact ⟨a,arr,rfl⟩
  obtain ⟨A,ha⟩ := hw.finset
  obtain ⟨w,ww,wl,last⟩ := σ.last_done (A:=A) (l:=ctaWord t x m)
    (fun w wr hit => (hw.writes wr hit).imp_right (ha w).mpr)
    (fun w h => by
      obtain ⟨_,arr⟩ := (ha w).mp h
      exact ⟨(BarWord.arr_ev arr).2.1,(BarWord.arr_ev arr).2.2.1⟩)
  obtain ⟨s,wv,_⟩ := hw.wv_bar σ.H.ok ww wl
  have past := hw.last σ.H.ok (p:=0) done (ctaId t) ww wl last
  rw [wv] at past
  apply σ.answer blocked ww wl last rfl wv
  · intro l'
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone
        (ctaWord t x m) := inferInstance
    simp [In,fp_own ev,Ev.fp,lone.byte]
  simp [acc?,ev,Op.withVal,Op.answers,Cond.eval,Val.phase] at past ⊢
  omega

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.CtaWait.answer
