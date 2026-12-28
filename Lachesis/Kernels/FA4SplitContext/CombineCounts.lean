import Kernels.FA4SplitContext.CombineHeap
import Kernels.FA4SplitContext.CombineKnown

/-! # Every consumed count byte comes from the scheduler -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j b n off k h s : Nat}
  {y : Ev Location} {r w : H.E} {l : Location} {v : Val} {x : Buffer}

theorem count_read (G : Supply H) (ht : t.1.val = 2) (hb : b < c.batch)
    (ev : H.X.ev r = .own t (t,i) k
        (.acc ⟨source c p.ℓ .counts (4*b) 4,.read .weak .ret v⟩))
    (hit : H.X.In r l) :
    (H.X.ctaOf r).1 ∈ [1,2] ∧ ∃ z, H.X.rf z l r ∧ ¬H.X.IsInit z ∧ H.X.ctaOf z = (0,0) ∧
      H.X.wv z ≠ .leftover := by
  have bound : 4*b+4 ≤ c.bytes .counts := by change 4*b+4 ≤ 4*c.batch; omega
  obtain ⟨s,hs,_⟩ := H.started (by omega : 0 < t.1.val) ev (by simp)
  have one := G.counts ht s hs b hb
  obtain ⟨j,hj,loc⟩ := (H.combine_bytes bound).2 _ (fp_own ev) hit
  have at_ := loc
  rw [Nat.add_assoc] at at_
  obtain ⟨who,z,rf,ni,cta⟩ := H.combine_count ev ht hit one hj loc
    (G.control (4*b+j) (by omega) l at_)
  obtain ⟨wr,_,hw,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  exact ⟨who,z,rf,ni,cta,one.known hj loc wr ni hw⟩

theorem counts (F : Frame H) (G : Supply H) (U : H.Units) (ht : t.1.val = 2)
    (pres : H.Present t) (who : H.X.thOf r = some t)
    (rd : H.X.Reads r) (hit : H.X.In r l) (hj : j < c.bytes .counts)
    (at_ : AtByte f.ℓ (c.base .counts+j) l) :
    (H.X.ctaOf r).1 ∈ [1,2] ∧ ∃ z, H.X.rf z l r ∧ ¬H.X.IsInit z ∧ H.X.ctaOf z = (0,0) := by
  cases observe F G U ht pres who with
  | own ev h =>
    obtain ⟨x,s,v,live,e⟩ := h.heap ht ev hit (global_of H at_)
    obtain ⟨_,lim,loc⟩ := CScan.word_byte H ht (input_size live) e hit
    obtain rfl := (loc.same H.contract lim hj at_).1
    rcases live with ⟨bad,_⟩|⟨_,hb⟩
    · cases bad
    obtain ⟨th,z,rf,ni,cta,_⟩ := count_read G ht hb e hit
    exact ⟨th,z,rf,ni,cta⟩
  | output _ _ ev => simp [Exec.Reads,acc?,ev,Op.reads] at rd
  | transfer _ live D which =>
    rcases which with rfl|rfl
    · obtain ⟨x,hx,_,lim,loc⟩ := D.heap G ht live hit
      obtain rfl := (loc.same H.contract lim hj at_).1
      simp at hx
    simp [Exec.Reads,acc?,D.write,Op.reads] at rd

theorem input_known (G : Supply H) (ht : t.1.val = 2)
    (live : x = .cuQ ∧ j ≤ c.batch ∨ x = .counts ∧ j < c.batch)
    (ev : H.X.ev r = .own t (t,i) k
        (.acc ⟨source c p.ℓ x (4*j) 4,.read .weak .ret v⟩))
    (rf : H.X.rf w l r) : H.X.wv w ≠ .leftover := by
  obtain ⟨wr,_,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  rcases live with ⟨rfl,le⟩|⟨rfl,lt⟩
  · have size : 4*j+4 ≤ c.bytes .cuQ := by change _ ≤ 4*(c.batch+1); omega
    obtain ⟨_,lim,loc⟩ := CScan.word_byte H ht size ev hr
    obtain ⟨z,v',hwv⟩ := G.clean _ lim _ loc w wr hw
    rw [In,fp,hwv,List.mem_singleton] at hw
    have names : H.X.fp r = (arrayBytes c p.ℓ .cuQ (4*j) 4).map (none,·) := by
      rw [fp_own ev]
      exact H.heap_names (i:=2) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes _ size))
    rw [In,names] at hr
    obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    subst z
    rw [wv,hwv,H.graph.initial_value hwv,H.input_byte (by simp) size (List.mem_range.mp hq)]
    simp
  obtain ⟨_,z,rf',_,_,known⟩ := count_read G ht lt ev hr
  rwa [H.ok.wf.rf_unique _ _ _ _ rf rf']

theorem Filled.known {src dst} {e d : H.E}
    (G : Supply H) (ht : t.1.val = 2)
    (live : FromPiece c p.ℓ src) (D : Filled H t i src dst v e r d)
    (rf : H.X.rf w l r) : H.X.wv w ≠ .leftover := by
  obtain ⟨wr,_,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨_,z,rf',ni,_⟩ := (D.used G ht live hr).1
  obtain rfl := H.ok.wf.rf_unique _ _ _ _ rf rf'
  obtain ⟨x,hx,off,n,size,bound,rfl,words⟩ := D.words G ht live
  obtain ⟨j,hj,loc⟩ := (H.combine_bytes bound).2 _ (fp_unit D.read) hr
  obtain ⟨_,_,one⟩ := words (j/4) (by omega)
  exact one.known (i:=j%4) (by omega)
    (by rwa [show c.base x+off+4*(j/4)+j%4=c.base x+off+j by omega]) wr ni hw

end Lachesis.FA4SplitContext.Combine
