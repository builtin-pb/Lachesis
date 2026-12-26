import Proofs.Exist.Address

/-!
# A unit cannot replace an object of the launch

The only unit actions that read and write are reductions and signals.
Their locations come from the ordinary address map. A unit which
writes to a counter or an allocator must therefore write without a
read. Immediately after an object such a write is invalid. This
argument concerns admitted prefixes alone, so safety can supply it
without a check on an arbitrary peer map.
-/

namespace Lachesis.Exist

open Front

variable {Th Cta Clu L R : Type} [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq R] {P : Prog Th Cta Clu L R}

theorem Basis.writesOnly (fit : Basis P) {t s r z} (h : Valid (P.env t) s r z)
    {bs} (hb : bs ∈ r.unit) {b} (ha : b ∈ bs) (hw : b.op.writes)
    {l} (hl : l ∈ b.fp) (res : P.space l = .res) : ¬b.op.reads := by
  obtain ⟨fp,op⟩ := b
  cases op <;> simp [Op.reads,Op.writes] at hw ⊢
  obtain ⟨w,n,loc⟩ := (Realizable.unit_facts h hb).2.2.1 _ _ _ _ _ ha l hl
  exact ((fit.locate t w n l loc).1 res).elim

theorem Basis.control (fit : Basis P) {l} (loc : Control P l) :
    P.space l = .res ∧ (P.init l = .arrived 0 ∨ P.init l = .bar ⟨[], 0, (0, none), 0⟩ ∨ ∃ s, P.init l = .tmem s) := by
  rcases loc with ⟨t,μ,n,rfl⟩|⟨t,b,rfl⟩|al
  · exact ⟨(fit.words.1 t μ n).1,.inl (fit.fresh t μ n)⟩
  · exact ⟨(fit.words.2.1 t b).1,.inr (.inl (fit.barriers t b).1)⟩
  · exact ⟨fit.alloc al,.inr (.inr (fit.allocators l al).1)⟩

/-- The latest write before a plain store is its immediate predecessor
in coherence if that predecessor writes this word alone. -/
theorem no_store {I : Ids} [I.One] {E : Type} {G : Exec I E} {rk : E → Nat}
    (seq : Gen.Seq G rk) (clean : ¬G.Invalid) {e z : E} {l : I.Loc} {v}
    (init : G.ev z = .init l v) (wi : G.WriteOnly e) (ni : ¬G.IsInit e) (here : G.In e l)
    (prev : ∀ w, G.Writes w → G.In w l → rk w < rk e → G.fp w = [l] ∧ (G.wv w).obj) :
    False := by
  classical
  obtain ⟨iz,wz,hz⟩ := Gen.of_init init
  have lt := seq.init z e iz ⟨_,hz,here⟩ (fun h => ni (h ▸ iz))
  let before := fun k => ∃ w, G.Writes w ∧ G.In w l ∧ rk w < rk e ∧ rk w = k
  obtain ⟨w,hw,hl,le,top⟩ := Nat.findGreatest_spec (P := before) (le_of_lt lt) ⟨z,wz,hz,lt,rfl⟩
  obtain ⟨single,obj⟩ := prev w hw hl le
  apply clean
  refine .inr (.inl ⟨w,e,(seq.co w e).mpr ⟨hw,wi.1,⟨_,hl,here⟩,le⟩,?_,obj,wi.2⟩)
  intro x wx xe
  obtain ⟨_,write,⟨m,hm,hit⟩,low⟩ := (seq.co _ _).mp wx
  obtain rfl : m = l := by simpa [Exec.In,single] using hm
  have high := ((seq.co _ _).mp xe).2.2.2
  rw [top] at low
  exact (Nat.not_lt.mpr (Nat.le_findGreatest (le_of_lt high)
    (show before (rk x) from ⟨x,write,hit,high,rfl⟩))) low

end Lachesis.Exist
