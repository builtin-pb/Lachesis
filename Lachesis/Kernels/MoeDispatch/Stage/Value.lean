import Kernels.MoeDispatch.Expert.Private

/-! # Every copied word came from this call's expert

The grid wait implies the whole expert grid has exited. In particular
the producer of the vector read by this stage thread has issued its
store. Coherence excludes an initial read and uniqueness identifies the
staging producer.
-/

namespace Lachesis.Dispatch.Stage
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {j r i k a b v z : Nat} {e w : H.E}
    (W : Expert.Private H)
    (plans : ∀ t : S.Thread, t.1.val/8%6 = 3 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
include W plans

theorem staged_byte {q : Val} (hr : r < 8)
    (idx : t.1.val = launch j 4 r) (staged : C.direct j r = false)
    (hv : v < 896*(8*C.slots j)) (hb : b < 4) (hz : z < 4)
    (rd : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val 8 (16*v+4*b) 4,.read .weak .ret q⟩))
    (past : H.PastGrid e)
    (rf : H.X.rf w (byte (localMem j r 5) (16*v+4*b+z)) e) :
    puts H.X w (localMem j r 5) (16*v+4*b+z) (C.data (localMem j r 4) (16*v+4*b+z)).val := by
  have hj : j < C.count := by have := H.contract.bound t.1; unfold launch at idx; omega
  obtain ⟨u,iu,vector⟩ := H.contract.expert_lane hj hr hv
  subst v
  have hk : u.1.val/8%6 = 3 := by unfold launch at iu; omega
  have cu : u.1.val/48 = j := by unfold launch at iu; omega
  have ru : u.1.val%8 = r := by unfold launch at iu; omega
  have lt : u.1.val < t.1.val := by unfold launch at iu idx; omega
  have rank : u.1.val%8 = t.1.val%8 := by unfold launch at iu idx; omega
  have ht : H.X.thOf e = some t := by simp [thOf,rd]
  have done := H.grid_exit ht past lt rank
  obtain ⟨Q,qa⟩ := plans u hk
  obtain ⟨p⟩ := Expert.trace Q hk
  rw [cu,ru,staged] at p
  obtain ⟨f,ev⟩ := p.sent qa done hb
  simp only [Bool.false_eq_true,ite_false] at ev
  have hu : H.X.thOf f = some u := by simp [thOf,ev]
  have cause := H.grid_cause hu ht past lt rank (by simp [Plain,tcgen05,issueOf,rd])
    (proxy_own rd) (H.own_launch rd)
  have region := H.tensor_at u.1 (i := 1) (p := 5) (by
    rw [hk,cu,ru]; simp [Calls.tensors,staged])
  have fp := H.heap_own ev region.memory
  rw [cu,ru] at fp
  have pos : (H.X.fp f)[z]? =
      some (byte (localMem j r 5) (16*(256*u.2.1.val+u.2.2.val)+4*b+z)) := by
    rw [fp]; exact AllReduce.globalBytes.get hz
  have write : H.X.Writes f := by simp [Writes,acc?,ev,Op.writes]
  have init : ¬H.X.IsInit w := fun h => H.ok.no_read_init rf h write
    (List.mem_of_getElem? pos) (not_init_own ev) (H.prior_ne hu ht lt) cause
  obtain ⟨hw,_,mem,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have eq := W.once hj hr hw init mem write (not_init_own ev) (List.mem_of_getElem? pos)
  subst w
  have supplied : ∀ ⦃a z⦄, H.X.Writes a → H.X.In a (byte (localMem (u.1.val/48) (u.1.val%8) 4) z) →
      H.X.IsInit a := by rw [cu,ru]; exact W.supplied hj hr
  have val := p.origin hk qa ev hb supplied z hz
  rw [cu,ru] at val
  refine ⟨write,z,pos,?_⟩
  rw [wv,acc?,ev]
  exact congrArg some val

theorem Plan.origin {x : Ev Location}
    (hr : r < 8) (idx : t.1.val = launch j 4 r) (staged : C.direct j r = false)
    (pa : P.Aligned) (p : Plan P r (C.slots j) t.2.1.val t.2.2.val false)
    (live : used t.2.1.val (C.slots j) p.count)
    (ha : a < if t.2.2.val < 128 then 4 else 3) (hb : b < 4)
    (ev : H.X.ev e = .own t
      (t,readAt (after (entry t.1.val) t.2.1.val t.2.2.val) t.2.2.val a+2) k x) :
    ∀ z < 4, bits ((p.vs a).get b % 2^32) (8*z) 8 =
      (C.data (localMem j r 4) (t.2.1.val*rowBytes+16*t.2.2.val+4096*a+4*b+z)).val := by
  have hk : t.1.val/8%6 = 4 := by unfold launch at idx; omega
  have ct : t.1.val/48 = j := by unfold launch at idx; omega
  have rt : t.1.val%8 = r := by unfold launch at idx; omega
  obtain ⟨hx,hu⟩ := H.stage_dims t hk
  rw [ct,rt,staged] at hx
  simp only [Bool.false_eq_true,ite_false] at hx
  have hj : j < C.count := ct ▸ H.contract.bound t.1
  have hm := (H.contract.valid.step j hj).1
  let v := 896*t.2.1.val+t.2.2.val+256*a
  have hv : v < 896*(8*C.slots j) := by unfold v; split at ha <;> omega
  have cast : t.2.1.val*rowBytes+16*t.2.2.val+4096*a = 16*v := by unfold v rowBytes; omega
  have mem : S.launches[t.1].memory 8 = localMem j r 5 := by
    have reg := H.tensor_at t.1 (i := 0) (p := 5) (by
      rw [hk,ct,rt]; simp [Calls.tensors,staged])
    exact reg.memory.trans (by rw [ct,rt])
  refine History.vector_word (vec := p.vs a) pa ev (p.staged_read rfl live ha) (by omega) hb mem
    (fun z => (C.data (localMem j r 4) (t.2.1.val*rowBytes+16*t.2.2.val+4096*a+4*b+z)).val) ?_
  intro e' rd z hz f rf
  rw [cast] at rd rf ⊢
  have earlier : entry t.1.val + Site.stageGrid <
      readAt (after (entry t.1.val) t.2.1.val t.2.2.val) t.2.2.val a := by
    unfold after readAt Site.stageGrid
    split_ifs <;> omega
  have past := Exchange.past pa rd earlier p.grid
  exact staged_byte W plans hr idx staged hv hb hz rd past rf

end Lachesis.Dispatch.Stage
