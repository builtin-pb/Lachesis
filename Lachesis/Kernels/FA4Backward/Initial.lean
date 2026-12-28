import Kernels.FA4Backward.Vector
import Kernels.FA4Backward.PrepareMath
import Kernels.DeepSeekRouter.Producer.InputBits

/-! # Recovering the caller's input numbers

A buffer may begin anywhere in its host allocation. Read four bytes at
that offset using the same allocation lookup as KLaunch.word, then use
the actual footprint after the launch map. No restriction on aliasing
between the inputs is needed. -/

namespace Lachesis.Backward
open Front Exec
variable {S : Launches} {D : Setup S} {x : Buffer} {a i k : Nat} {l : Loc}

theorem Setup.Access.initial (h : D.Access x a 4) (hx : x.input = true)
    (hi : i < 4) (loc : D.A.ℓ.allocLoc 1 (a+i) = some l) :
    S.prog.init (none,l) = .num (D.A.ℓ.word a / 256^i % 256) := by
  have lo := h.lo
  have up := h.hi
  obtain ⟨b,hb,hl,hu,init⟩ := D.inv.memory.ready x hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  have adm := D.adm.2.1 D.A (by rw [D.ls];simp)
  have found : D.A.ℓ.allocs.find? (fun c => c.base ≤ a ∧ a + 4 ≤ c.base+c.size) = some b := by
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (xs := D.A.ℓ.allocs) (p := fun d =>
        d.base ≤ a ∧ a+4 ≤ d.base+d.size)).mpr ⟨b,hb,by simp; omega⟩)
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hc)
    have hp := List.find?_some hc
    simp only [decide_eq_true_eq] at hp
    obtain rfl : k = j := by
      by_contra ne
      rcases adm.2.1.apart k j c b hk hj ne with h|h <;> omega
    exact hc.trans (hk.symm.trans hj)
  have written (k : Nat) (hk : k < 4) : (b.init (a-b.base+k)).isSome := by
    rw [show a-b.base+k = D.c.base x-b.base+(a-D.c.base x+k) by omega]
    exact init _ (by omega)
  have byte : (b.init (a-b.base+i)).map Fin.val = some (D.A.ℓ.word a / 256^i % 256) := by
    rw [KLaunch.word,found,Option.map_some,Option.getD_some]
    have out := Router.History.byte_of_sum (fun k => b.init (a-b.base+k)) written hi
    rw [bits,pow_mul,show 2^8 = 256 from rfl] at out
    exact out
  have eq := allocLoc_eq _ hj (show b.base ≤ a+i by omega)
    (show a+i+1 ≤ b.base+b.size by omega) (Nat.mod_one _) Nat.one_pos
    (fun k c hc => adm.2.1.apart k j c b hc hj)
  rw [show a+i-b.base = a-b.base+i by omega] at eq
  rw [Option.some.inj (loc.symm.trans eq)]
  rw [adm.2.2.2.1 j b hj,(D.inv.common D.A (by simp)).2.2.2.1] at byte
  obtain ⟨v,hv,ev⟩ := Option.map_eq_some_iff.mp byte
  change S.init j (a-b.base+i) = some v at hv
  simp only [Launches.prog,hv,ev]

namespace History

variable (H : History S) {e : H.E} {t : S.Thread}

/-- Freshness of the scratch and result buffers excludes every non-initial
writer to this byte, in any of the five launches. -/
theorem input_source (cf : Confined D.c D.A.ℓ H.X) (hx : x.input = true)
    (ha : D.c.base x ≤ a) (hb : a < D.c.base x + D.c.bytes x)
    (loc : D.A.ℓ.allocLoc 1 a = some l) {r : H.E} (rf : H.X.rf e (none,l) r) :
    H.X.IsInit e := by
  by_contra ne
  obtain ⟨write,_,inside,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨y,hy,j,hj,loc',eq,he⟩ := cf.2 e (none,l) write ne inside (by rw [H.graph.space]; rfl)
  obtain rfl := (Prod.mk.inj he).2
  have := D.inv.fresh_byte hy hj (y:=x) (p:=a-D.c.base x) (by omega)
    eq (by rw [Nat.add_sub_of_le ha]; exact loc)
  rw [this.1,hx] at hy; contradiction

theorem input_read (cf : Confined D.c D.A.ℓ H.X) (hx : x.input = true)
    (ok : D.Access x a 4) {val : Val}
    (read : H.X.ev e = .own t (t,i) k (.acc ⟨D.localBytes t a 4, .read .weak .ret val⟩))
    (fallback : Nat) : val.loaded 4 fallback = D.A.ℓ.word a := by
  obtain ⟨ls,hb,he,_⟩ := ok.bytes t (win:=.sp .global) (.inl rfl)
  have hf : H.X.fp e = ls.map (none,·) := by
    rw [fp_own read]
    simp only [Ev.fp,he,D.inv.mapped_bytes D.ls hb]
  have lo := ok.lo
  have hi := ok.hi
  obtain ⟨v,hv,eq⟩ := rv_of_inits H.ok (r := e)
    (by simp [Exec.Reads,acc?,read,Op.reads]) hf (D.A.ℓ.word a) (by
      intro w g rf
      have hl := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
      rw [Exec.In,hf] at hl
      obtain ⟨l',h',rfl⟩ := List.mem_map.mp hl
      obtain ⟨j,hj,loc⟩ := mapM_mem hb l' h'
      rw [List.mem_range] at hj
      exact H.input_source cf hx (by omega) (by omega) loc rf)
    (by
      intro j g u w hg hw
      obtain ⟨l',hl,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ hg)
      have atj := (mapM_getElem? hb).2 j
      have hj : j < 4 := by
        have len := (mapM_getElem? hb).1.trans List.length_range
        exact ((List.getElem?_eq_some_iff.mp hl).choose).trans_eq len
      rw [List.getElem?_range hj,hl] at atj
      rw [H.graph.initial_value hw]
      exact ok.initial hx hj atj)
    (by
      intro g hg
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
      rw [H.graph.space]; rfl)
  have num : val = .num v := by rw [← hv,rv,acc?,read]; rfl
  rw [num,Val.loaded]
  have len := (mapM_getElem? hb).1.trans List.length_range
  rw [List.length_map,len,Nat.mod_eq_of_lt (show D.A.ℓ.word a < 256^4 from Prepared.word_lt _ _)] at eq
  exact eq

end History
end Lachesis.Backward
#print axioms Lachesis.Backward.History.input_read
