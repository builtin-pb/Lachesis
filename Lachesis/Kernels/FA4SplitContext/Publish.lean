import Kernels.DeepSeekRouter.Final
import Kernels.FA4SplitContext.Handoff

/-! # Word-level publication by the scheduler, forward and combine

A component can be a proper part of a store. In particular the uniqueness
of the writer is a claim about each byte, independent of the width with
which the consumer later loads that byte.
-/

namespace Lachesis.FA4SplitContext.History
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)

theorem field_byte {d n j w : Nat} (hj : j < n) :
    w.field d n / 256^j % 256 = w / 256^(d+j) % 256 := by
  have power : 256^n = 256^j * 256^(n-j) :=
    (congrArg (fun k => 256^k) (Nat.add_sub_of_le hj.le).symm).trans (pow_add _ _ _)
  rw [Nat.field,power,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),
    Nat.div_div_eq_div_mul,pow_add]

theorem publish {t : S.Thread} {w : H.E} {q k fp v ls addr n d}
    (ev : H.X.ev w = .own t q k (.acc ⟨fp,.write .weak v⟩))
    (bytes : bytesAt f.ℓ addr n = some ls)
    (distinct : (H.X.fp w).Nodup)
    (slice : ∀ j l, ls[j]? = some l → (H.X.fp w)[d+j]? = some (none,l))
    (sole : ∀ l ∈ ls, ∀ b, H.X.Writes b → ¬H.X.IsInit b → H.X.In b (none,l) → b = w) :
    Once f.ℓ H.X (t.1.val,t.2.1.val) addr n (v.field d n) ∧
    ∀ l ∈ ls, ∀ b, H.X.Writes b → ¬H.X.IsInit b → H.X.In b (none,l) → H.X.IsThread b := by
  have wr : H.X.Writes w := by simp [Writes,acc?,ev,Op.writes,Op.mapR]
  have size : ls.length = n := (mapM_getElem? bytes).1.trans List.length_range
  have who : H.X.ctaOf w = (t.1.val,t.2.1.val) := by
    obtain ⟨_,_,_,_,_,cta,_⟩ := H.graph
    rw [ctaOf_own ev,cta]
    rfl
  refine ⟨⟨ls,bytes,?_,?_⟩,?_⟩
  · apply Router.ends_word H.ok
    · intro l hl
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hl
      obtain ⟨_,_,_,_,_,_,_,sp,_⟩ := H.graph
      rw [sp]
      rfl
    · rw [List.length_map,size]
      exact Nat.mod_lt _ (by positivity)
    · intro j l hj
      rw [List.getElem?_map] at hj
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hj
      have hit : H.X.In w (none,z) := List.mem_of_getElem? (slice _ _ hz)
      have bound := (List.getElem?_eq_some_iff.mp hz).1.trans_eq size
      refine ⟨w,wr,hit,distinct,⟨_,_,slice _ _ hz,by simp [wv,acc?,ev],field_byte bound⟩,?_⟩
      intro b wb ib
      by_cases init : H.X.IsInit b
      · exact .inr (H.ok.wf.co_init b w init wr ⟨_,ib,hit⟩ (by rintro rfl; exact not_init_own ev init))
      exact .inl (sole _ (List.mem_of_getElem? hz) b wb init ib)
  · intro l hl
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
    exact ⟨w,wr,not_init_own ev,List.mem_of_getElem? (slice j l hj),who,sole l hl⟩
  · intro l hl b wb ib hit
    rw [sole l hl b wb ib hit]
    exact ⟨_,_,_,_,ev⟩

end Lachesis.FA4SplitContext.History

#print axioms Lachesis.FA4SplitContext.History.publish
