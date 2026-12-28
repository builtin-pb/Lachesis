import Kernels.FA4SplitContext.CombineForecast
import Kernels.FA4SplitContext.CScanInputs
import Kernels.FA4SplitContext.CScanSlice
import Kernels.FA4SplitContext.Units

/-! # Inputs consumed by the third launch -/

namespace Lachesis.FA4SplitContext.Combine
open Front Exec
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a}

structure Supply (H : History c S p f a) : Prop where
  clean : ∀ i < c.bytes .cuQ, ∀ l, AtByte f.ℓ (c.base .cuQ+i) l →
    ∀ w, H.X.Writes w → H.X.In w l → H.X.IsInit w
  control : ∀ i < c.bytes .counts, ∀ l, AtByte f.ℓ (c.base .counts+i) l →
    ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.In w l → H.X.IsThread w
  counts : ∀ {t : S.Thread}, t.1.val = 2 → ∀ e, H.X.ev e = .own t (t,0) 0 (.asyncWait .start) →
    ∀ b < c.batch, Once f.ℓ H.X (0,0) (c.base .counts+4*b) 4 (c.count b)
  store : ∀ x ∈ [Buffer.part,.logs], ∀ i < c.bytes x, ∀ l, AtByte f.ℓ (c.base x+i) l →
    ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.In w l → H.X.IsThread w
  posted : ∀ {t : S.Thread}, t.1.val = 2 → ∀ e, H.X.ev e = .own t (t,0) 0 (.asyncWait .start) →
    ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ s < c.count b, ∀ e < 128,
      ∃ x o z, Once f.ℓ H.X (1,x) (c.base .part + 4*c.vector (c.q b+i) h e s) 4 o ∧
        Once f.ℓ H.X (1,x) (c.base .logs + 4*c.logIndex (c.q b+i) h s) 4 z

theorem Supply.scan (G : Supply H) (u : S.Thread) (ht : u.1.val = 2) : CScan.Inputs H u 11 :=
  CScan.inputs H ht G.clean G.control (G.counts ht)

open Classical in
noncomputable def word (H : History c S p f a) (addr : Nat) :=
  if h : ∃ v, ∃ b, Once f.ℓ H.X (1,b) addr 4 v then h.choose else 0

theorem word_eq {addr v b} (one : Once f.ℓ H.X (1,b) addr 4 v) :
    word H addr = v := by
  have has : ∃ v, ∃ b, Once f.ℓ H.X (1,b) addr 4 v := ⟨v,b,one⟩
  obtain ⟨_,a,ha,read,_⟩ := has.choose_spec
  obtain ⟨a',ha',read',_⟩ := one
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  rw [word,dif_pos has]
  exact (read' _).mp ((read _).mpr rfl)

theorem Supply.confined (G : Supply H) {x : Buffer} {off n : Nat} {i y : H.E} {v : Val}
    (hx : x ∈ [Buffer.part,.logs]) (bound : off+n ≤ c.bytes x)
    (rd : H.X.ev y = .unit i ⟨source c p.ℓ x off n,.read .weak (.feed .src) v⟩)
    (l) (hit : H.X.In y l) :
    ∀ z, H.X.Writes z → ¬H.X.IsInit z → H.X.In z l → H.X.IsThread z := by
  obtain ⟨j,hj,at_⟩ := (H.combine_bytes bound).2 y (fp_unit rd) hit
  rw [Nat.add_assoc] at at_
  exact G.store x hx (off+j) (by omega) l at_

end Lachesis.FA4SplitContext.Combine
