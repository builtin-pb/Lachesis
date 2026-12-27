import Kernels.AllReduce.SharedSafety

/-! # What the three shared loads return

For a sum the store and load cover the same four bytes. For a copy
the four bytes are a word inside a sixteen-byte write, whose value on
each byte came from the corresponding global read. -/

namespace Lachesis.AllReduce.History.DynamicRows
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
variable (D : H.DynamicRows) {t : S.Thread} {a e i f : H.E} {g d v : ℕ}

private theorem eight (t : S.Thread) (g d b : ℕ) :
    (H.X.space (cellByte t g d b)).bits = 8 := by
  rw [H.graph.space]
  simp only [cellByte,Launches.prog,Option.bind_some,List.getElem?_eq_getElem t.1.isLt,Option.elim_some]
  rfl

theorem value (h : D.load t g d e) (s : D.owner t g d a) (hv : H.X.wv a = .num v) :
    H.X.rv e = .num (bits v (8*part g d) 32) := by
  obtain ⟨hr,_,fp⟩ := D.load_fp h
  have all := D.from_owner h s
  rcases H.ok.wf.rv_wf e hr with ⟨obj,w,l,rf,src⟩|⟨⟨n,hn,bound⟩,parts⟩
  · rw [src,H.ok.wf.rf_unique w a l e rf (all l (H.ok.wf.rf_wf w l e rf).2.2.2),hv] at obj
    cases obj
  have hk (l) (hl : l ∈ H.X.fp e) : (H.X.space l).bits = 8 := by
    obtain ⟨b,_,rfl⟩ := (D.load_cell h hl).loc
    exact eight _ _ _ _
  rw [width_sum hk,fp] at bound
  rw [hn]; congr 1
  refine num_eq_of_parts (k:=8) (len:=4) bound (Nat.mod_lt _ (by decide : 0<2^32)) ?_
  intro b hb
  have he : (H.X.fp e)[b]? = some (cellByte t g d b) := by rw [fp]; exact sharedBytes.get hb
  have ha := (D.write_fp s (D.loads h).2.2.1).2.2.2 b hb
  have hl := List.mem_of_getElem? he
  have got := (parts a _ (all _ hl)).2 b _ (bits v (8*(part g d+b)) 8) he ha
    (by rw [hv,hk _ hl,Val.part])
  rw [hn,hk _ hl,Val.part,Option.some.injEq] at got
  rw [got]
  unfold bits
  rw [bits_mod _ 32 _ 8 (by omega),Nat.div_div_eq_div_mul,←pow_add,←Nat.mul_add]

theorem sum_value (h : D.load t 0 d e) (s : D.sum t d a) (hv : H.X.wv a = .num v) :
    H.X.rv e = .num (v%2^32) := by
  simpa [part,bits] using D.value h (.inl ⟨rfl,s⟩) hv

theorem copy_value (h : D.load t g d e) (s : D.copy t g i f a) (hv : H.X.rv f = .num v) :
    H.X.rv e = .num (bits v (32*d) 32) := by
  obtain ⟨_,hg,_,_,ha⟩ := D.copies s
  have hv' : H.X.wv a = .num v := by rw [wv,acc?,ha]; exact hv
  rw [D.value h (.inr ⟨i,f,s⟩) hv',part,ite_eq_right (by omega : g≠0),←Nat.mul_assoc]

theorem copied_number (k : ℕ) (hk : k < 8)
    (h : D.load t g (k/2) e) (hg : g ≠ 0) (hv : H.X.rv e = .num v) :
    Number (Finds S C H.X (t.1.val/16) (t.1.val%8) (if g=1 then .residual else .gamma))
      ((if g=1 then 7168*t.2.1.val else 0)+(8*t.2.2.val+k)) (bits v (16*(k%2)) 16) := by
  obtain ⟨i,f,a,_,_,_,s,_⟩ := D.waited h hg
  obtain ⟨_,_,_,hf,_⟩ := D.copies s
  obtain ⟨u,hu,_⟩ := D.tensors.read hf
  rw [Val.num.inj (hv.symm.trans (D.copy_value h s hu)),half_in_word,←Nat.add_assoc]
  exact D.tensors.read_number hf hu (by split_ifs <;> omega) k (by omega)

#print axioms safe
#print axioms sum_value
#print axioms copy_value
#print axioms copied_number

end Lachesis.AllReduce.History.DynamicRows
