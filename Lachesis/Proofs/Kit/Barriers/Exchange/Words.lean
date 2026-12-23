import Proofs.Kit.Protocol.Window
import Proofs.Kit.ByLocation
import Proofs.Kit.Param

/-!
# Safety of an individual barrier byte

Use the very same word and cover that the phase induction used. The
only observations still to classify are read-only accesses. In particular
the initial nonblocking probe of a parity wait is not an acquire.
-/

namespace Lachesis.Exec.Protocol.Plan.Word

variable {I : Ids} [I.One] {W E : Type} {G : Exec I E} {p : Plan W E} {w : W} {z : E}
  {l : I.Loc} {done : Prop} (h : p.Word G w z) (rules : p.Rules G) (ha : G.Admitted)
  (hl : G.In z l)

include h rules ha hl

theorem protect
    (clear : ∀ {a}, G.IsInit a → G.In a l → a ≠ z → (G.wv a).obj = false)
    (start : ∀ op ∈ G.acc? z, op.2.defined)
    (readOnly : ∀ {b}, G.Reads b → ¬G.Writes b → G.In b l →
      p.Wait w b ∨ ((p.mode w).named = false ∧ G.SameFp b z ∧
        ∃ t r k fp sem odd v, G.ev b = .own t r k (.acc ⟨fp,.read sem (.test (.parity odd)) v⟩)))
    (space : G.space l ≠ .local)
    (lifetime : done → ∀ {a}, G.Remote a l → G.InLifetime (G.home l) a) :
    G.Protected l done := by
  have writer {a} (hw : G.Writes a) (ni : ¬G.IsInit a) (inByte : G.In a l) :
      a = z ∨ p.Arr w a :=
    (h.cover _ hw ⟨_,inByte,hl⟩).resolve_left (fun hi => ni hi.1)
  have read {b} (hb : G.Reads b) (ni : ¬G.IsInit b) (inByte : G.In b l) :
      G.SameFp b z ∧ G.obj b ∧ ∀ op ∈ G.acc? b, op.2.defined := by
    by_cases hw : G.Writes b
    · have arr := (writer hw ni inByte).resolve_left (by rintro rfl; exact h.fresh hb)
      obtain ⟨_,hh⟩ := rules.modifies arr
      refine ⟨h.arr _ arr,hh.obj,?_⟩
      obtain ⟨m,k,hk⟩ := arr
      exact ((rules.good ha b).arr hk).defined
    rcases readOnly hb hw inByte with wait | ⟨unnamed,same,_,_,_,_,_,_,_,probe⟩
    · obtain ⟨_,ret⟩ := rules.returns ha wait
      refine ⟨h.wait _ wait,?_,ret.defined⟩
      obtain ⟨_,hw⟩ := wait
      rcases rules.test hw with ⟨_,⟨_,_,_,_,_,_,he⟩⟩ | ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,he⟩⟩ <;>
        simp [obj,acc?,he,Op.obj,Cond.obj]
    · exact ⟨same,by simp [obj,acc?,probe,Op.obj,Cond.obj],rules.test_defined ha h unnamed same probe⟩
  have first {a} (hr : G.Reads a) (ni : ¬G.IsInit a) (inByte : G.In a l) (nz : ¬G.IsInit z) :
      G.Cause z a := (h.first a hr (read hr ni inByte).1 ni).resolve_left nz
  have other {a} (mem : G.IsMemOp a) (ni : ¬G.IsInit a) (inByte : G.In a l) :
      a = z ∨ G.Reads a := by
    rcases mem with hr | hw
    · exact .inr hr
    rcases writer hw ni inByte with eq | arr
    · exact .inl eq
    exact .inr (rules.modifies arr).choose_spec.reads
  refine ⟨?_,?_,?_,?_,fun _ _ _ _ _ _ => space,lifetime,?_⟩
  · intro a b ne hw mem hi hj al bl _
    rcases writer hw hi al with rfl | arr
    · have hr := (other mem hj bl).resolve_left (Ne.symm ne)
      exact .inr (.inl (first hr hj bl hi))
    rcases other mem hj bl with rfl | hr
    · exact .inr (.inr (first (rules.modifies arr).choose_spec.reads hi al hj))
    exact .inl (.inl (h.strong a arr _ hr (read hr hj bl).1 hj))
  · intro a _ hr hi ho al _ _
    exact (Bool.false_ne_true (ho.symm.trans (read hr hi al).2.1)).elim
  · intro _ a hi mem al
    rcases other mem hi al with rfl | hr
    · exact start
    exact (read hr hi al).2.2
  · intro a b co _ ho hw hj al bl
    rcases writer hw.1 hj bl with rfl | arr
    · have ne : a ≠ _ := fun e => ha.wf.co_irrefl _ (e ▸ co)
      by_cases hi : G.IsInit a
      · exact Bool.false_ne_true ((clear hi al ne).symm.trans ho)
      have hw' := (ha.wf.co_wf _ _ co).1
      have ar := (writer hw' hi al).resolve_left ne
      exact ha.co_cycle co (ha.co_of_cause hw.1 hw' ⟨_,bl,al⟩ ne.symm
        (first (rules.modifies ar).choose_spec.reads hi al hj))
    exact hw.2 (rules.modifies arr).choose_spec.reads
  · intro _ _ a hw hi al _
    rcases writer hw hi al with rfl | ⟨m,k,hk⟩
    · rw [h.value]
      cases p.mode w <;> rfl
    obtain ⟨_,_,hh⟩ := ((rules.good ha _).arr hk).history
    rw [hh.value]
    cases p.mode w <;> rfl

end Lachesis.Exec.Protocol.Plan.Word

/-!
## Loading pieces of a numeric write

An element of a vector load may be smaller than the write of the
message. Use exactly the bytes at its own significance. The model
does not determine the unused high bits of the smaller read.
-/

namespace Lachesis.Exec.Admitted

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {r w : E} {x y k off : Nat}
  (h : G.Admitted)

include h

theorem loaded_slice (hr : G.Reads r)
    (hw : G.wv w = .num x)
    (source : ∀ l, G.In r l → G.rf w l r)
    (size : (G.fp r).length = k)
    (slice : ∀ i l, (G.fp r)[i]? = some l → (G.fp w)[off+i]? = some l ∧ (G.space l).bits = 8)
    (load : Loaded k (G.rv r) y) : y = x / 256^off % 256^k := by
  rcases h.wf.rv_wf r hr with ⟨ho,a,l,ha,hv⟩ | ⟨⟨n,hn,_⟩,bytes⟩
  · have eq := h.wf.rf_unique _ _ _ _ ha (source l (h.wf.rf_wf _ _ _ ha).2.2.2)
    rw [hv,eq,hw] at ho
    cases ho
  rw [hn] at load
  change y = n % 2^(8*k) at load
  rw [load,pow_mul]
  apply mod_of_bytes
  intro i hi
  rw [← size] at hi
  have pos := List.getElem?_eq_getElem hi
  obtain ⟨atW,width⟩ := slice i _ pos
  have piece := (bytes w _ (source _ (List.getElem_mem hi))).2 i (off+i) (x / 256^(off+i) % 256)
    pos atW (by rw [hw,width,part_eight])
  rw [width,hn,part_eight] at piece
  rw [Nat.div_div_eq_div_mul,← pow_add]
  exact Option.some.inj piece

/-- A write read back as two consecutive elements. A response has
two 8-byte elements and is packed low element first. -/
theorem loaded_pair {a b : E} {lo hi : Nat}
    (hw : G.wv w = .num x) (num : x < 256^(k+k))
    (fp : G.fp w = G.fp a ++ G.fp b)
    (bytes : ∀ l ∈ G.fp w, (G.space l).bits = 8)
    (elem : ∀ r ∈ [a,b], G.Reads r ∧ ¬G.IsInit r ∧
      (G.fp r).length = k ∧ ∀ l, G.In r l → G.rf w l r)
    (low : Loaded k (G.rv a) lo) (high : Loaded k (G.rv b) hi) :
    cat (8*k) hi lo = x ∧ lo = bits x 0 (8*k) ∧ hi = bits x (8*k) (8*k) := by
  obtain ⟨ha,-,sa,srca⟩ := elem a (by simp)
  obtain ⟨hb,-,sb,srcb⟩ := elem b (by simp)
  have left := h.loaded_slice (off := 0) ha hw srca sa (fun i l hit => by
    have atW : (G.fp w)[0+i]? = some l := by
      rw [fp,Nat.zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]
    exact ⟨atW,bytes l (List.mem_of_getElem? atW)⟩) low
  have right := h.loaded_slice (off := k) hb hw srcb sb (fun i l hit => by
    have atW : (G.fp w)[k+i]? = some l := by
      rw [fp,List.getElem?_append_right (by omega),sa,Nat.add_sub_cancel_left,hit]
    exact ⟨atW,bytes l (List.mem_of_getElem? atW)⟩) high
  have mx : x / 256^k < 256^k := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
    exact num
  refine ⟨?_,by simpa [bits,pow_mul] using left,by simpa [bits,pow_mul] using right⟩
  rw [cat,left,right,pow_zero,Nat.div_one,pow_mul]
  change x % 256^k % 256^k + 256^k * (x / 256^k % 256^k % 256^k) = x
  rw [Nat.mod_mod,Nat.mod_mod,Nat.mod_eq_of_lt mx,Nat.mod_add_div]

end Lachesis.Exec.Admitted
