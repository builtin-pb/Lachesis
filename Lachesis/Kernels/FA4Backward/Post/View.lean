import Kernels.FA4Backward.Post.Bytes
import Kernels.FA4Backward.Post.Records
import Kernels.FA4Backward.Contribution

/-! # Converter words in a completed execution

Recover the actual register pair from the logged read. Both columns
belong to the same live row. The clearing and contribution events for
each column suffice to place all their writers before this read. At
the destination, the guarded store writes two halves of a reload.
-/

namespace Lachesis.Backward.Post
open Front Setup Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {x : Grad}
  {i j k r : Nat} {c : Calculation}

/-- Every noninitial writer of an accumulator byte belongs to launch
zero or one. Use the issuer of the reduction, including when the unit
has no executing thread of its own. -/
private theorem writers {y : Cell} {ls : List Loc} {ev : Nat → H.E} {w : Nat → Nat}
    (prod : ∀ p ∈ labels D.c y, H.Contribution ls (writer D.c y p) (w p) (ev p))
    (cover : H.Covers D.c y ls ev)
    {l : Loc} (hl : l ∈ ls) {s : H.E} (wr : H.X.Writes s) (non : ¬H.X.IsInit s)
    (hit : H.X.In s (none,l)) : ∃ u : S.Thread, H.X.thOf s = some u ∧ u.1.val < 2 := by
  obtain ⟨z,clear,only⟩ := cover l hl
  rcases only s wr non hit with mem|⟨hx,rfl⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨u,_,_,_,_,_,_,block,issue,unit,_⟩ := prod p hp
    have launch := (Prod.mk.inj block).1
    exact ⟨u,by simp only [Exec.thOf,unit,issue],by omega⟩
  obtain ⟨⟨_,_,_,_,u,issuer,launch⟩,_⟩ := clear hx
  exact ⟨u,issuer,by omega⟩

namespace Computed

theorem load_event (h : Computed D H x t c) (all : S.prog.Executes H.runs H.X)
    (hi : i < 64) :
    ∃ n e, (H.runs t)[n]? = some (loadRecord D x t (i/2) (c.scale.answers (i/2))) ∧
      H.X.ev e = .own t (t,n) 0 (.acc
        ⟨D.localBytes t (source D x t (i/2)+(i%2)*8) 8,
          .read .weak .ret ((c.scale.answers (i/2)).own (i%2))⟩) := by
  have mem := load_mem D x t c.scale.answers (by omega : i/2 < 32)
  have log : loadRecord D x t (i/2) (c.scale.answers (i/2)) ∈ c.records D x t :=
    .tail _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ mem))))
  obtain ⟨n,hr⟩ := h.locate log
  unfold loadRecord at hr
  obtain ⟨e,he⟩ := all.own_event (History.load hr (by omega : i%2 < 2))
  exact ⟨n,e,hr,he⟩

/-- Only the two words of this register need a producer classification.
The chosen word may already have a particular final value, for instance
from `History.gradient`. No agreement of reduction orders is needed. -/
theorem converts (h : Computed D H x t c) (ht : Active D x t)
    (all : S.prog.Executes H.runs H.X) (live : tid t < left D x t)
    (hi : i < 64) (hk : k < 2)
    (inputs : ∀ b < 2,
      let y := cell D x t (tid t) (2*i+b)
      ∃ ls, ∃ (ev : Nat → H.E) (w : Nat → Nat), bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls ∧
        (∀ p ∈ labels D.c y, H.Contribution ls (writer D.c y p) (w p) (ev p)) ∧
        H.Covers D.c y ls ev)
    (fin : Final D.A.ℓ H.X (source D x t (i/2)+(i%2)*8+4*k) 4 r) :
    Converts x r (bits (c.scale.pairs i) (16*k) 16) := by
  obtain ⟨_,e,_,read⟩ := h.load_event all hi
  let a := source D x t (i/2)+(i%2)*8
  have ok : D.Access (.accum x) a 8 := (ht.source_lane hi hk).1
  obtain ⟨ls,hb,_,_⟩ := ok.bytes t (win:=.sp .global) (.inl rfl)
  have seen : ∀ s, H.X.Writes s → ¬ H.X.IsInit s → H.X.Overlap s e → H.X.Cause s e := by
    rintro s wr non ⟨g,hit,here⟩
    rw [Exec.In,Bytes.footprint hb read] at here
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp here
    obtain ⟨d,hd,loc⟩ := mapM_mem hb l hl
    have small := List.mem_range.mp hd
    have half : d/4 < 2 := by omega
    obtain ⟨ws,ev,w,bytes,prod,cover⟩ := inputs (d/4) half
    have inside : l ∈ ws := by
      rw [(ht.source_lane hi half).2] at bytes
      refine List.mem_iff_getElem?.mpr ⟨d%4,?_⟩
      rw [← (mapM_getElem? bytes).2 (d%4),List.getElem?_range (by omega : d%4 < 4),
        Option.bind_some]
      change D.A.ℓ.allocLoc 1 (a+4*(d/4)+d%4) = some l
      rw [show a+4*(d/4)+d%4 = a+d by omega]
      exact loc
    obtain ⟨u,issuer,before⟩ := writers (D:=D) prod cover inside wr non hit
    exact Bytes.visible read issuer (before.trans_le (by rw [ht.launch]; cases x <;> decide))
  have both : ∀ b < 2, ∃ z, Final D.A.ℓ H.X (a+4*b) 4 z := by
    intro b lt
    obtain ⟨_,_,_,bytes,prod,cover⟩ := inputs b lt
    obtain ⟨z,_,hz⟩ := H.collected D.inv D.ls D.adm all (ht.valid live (by omega : 2*i+b < 128))
      bytes prod cover
    rw [(ht.source_lane hi lt).2] at hz
    exact ⟨z,hz⟩
  have num := Bytes.numeric ok read seen both
  have eq : bits (c.scale.raw i) (32*k) 32 = r :=
    Bytes.read_half ok read seen num hk fin ((c.scale.picks (i/2)).num (i%2))
  rw [← eq]
  exact ConvertTrace.converts h.1 hi hk

/-- The first store is guarded together with its reload. The other
fifteen stores follow the unguarded reloads and have individual guards. -/
theorem store_event (h : Computed D H x t c) (all : S.prog.Executes H.runs H.X)
    (hj : j < 16) (live : row t j < left D x t) (hi : i < 4) :
    ∃ n e, (H.runs t)[n]? = some (stored D x t j (vectorValues c.answers c.choices j)) ∧
      H.X.ev e = .own t (t,n) 0 (.acc ⟨D.localBytes t (dest D x t j+i*4) 4,
        .write .weak (pending c.answers c.choices j i % 2^32)⟩) := by
  have mem : stored D x t j (vectorValues c.answers c.choices j) ∈
      outputLog D x t c.answers c.choices := by
    unfold outputLog
    cases j with
    | zero =>
      apply List.mem_append_right
      apply List.mem_append_left
      rw [leading,ite_eq_left live]
      exact .head _
    | succ j =>
      apply List.mem_append_left
      refine List.mem_reverse.mpr (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩)
      rw [emit,ite_eq_left live]
      exact .head _
  have log : stored D x t j (vectorValues c.answers c.choices j) ∈ c.records D x t :=
    .tail _ (List.mem_append_left _ mem)
  obtain ⟨n,hr⟩ := h.locate log
  unfold stored at hr
  have hv : (vectorValues c.answers c.choices j)[i]? = some (pending c.answers c.choices j i) :=
    by interval_cases i <;> rfl
  obtain ⟨e,he⟩ := all.own_event (History.store hr hi hv)
  exact ⟨n,e,hr,he⟩

theorem output (h : Computed D H x t c) (ht : Active D x t)
    (all : S.prog.Executes H.runs H.X) (hj : j < 16) (live : row t j < left D x t)
    (hi : i < 4) (hk : k < 2)
    (only : ∀ n e, (H.runs t)[n]? = some (stored D x t j (vectorValues c.answers c.choices j)) →
      H.X.ev e = .own t (t,n) 0 (.acc ⟨D.localBytes t (dest D x t j+i*4) 4,
        .write .weak (pending c.answers c.choices j i % 2^32)⟩) →
      ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w e → w = e) :
    let y := cell D x t (row t j) (column t+(2*i+k))
    Final D.A.ℓ H.X (D.c.matrix (.result x) y.b y.h y.i y.e) 2
      (bits (pending c.answers c.choices j i) (16*k) 16) := by
  intro y
  obtain ⟨n,e,hr,he⟩ := h.store_event all hj live hi
  obtain ⟨ok,_,addr⟩ := ht.dest_lane live hi hk
  have fin := Bytes.store_half ok he (only n e hr he) hk
  have part : bits (pending c.answers c.choices j i % 2^32) (16*k) 16 =
      bits (pending c.answers c.choices j i) (16*k) 16 :=
    bits_mod (pending c.answers c.choices j i) 32 (16*k) 16 (by omega)
  rw [part,← addr] at fin
  exact fin

end Computed
end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.Computed.converts
#print axioms Lachesis.Backward.Post.Computed.output
