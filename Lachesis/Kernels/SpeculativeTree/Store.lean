import Kernels.SpeculativeTree.WalkRun
import Kernels.SpeculativeTree.GridBefore
import Kernels.AllReduce.Ring.Thread
import Proofs.Kit.Memory

/-! # Select the last of several identical stores by one lane -/
namespace Lachesis.SpeculativeTree.History
open Front Exec

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t u : S.Thread} {a : Tensor} {i j v : Nat}
  {e f : H.E}

theorem Stored.writer (h : H.Stored e t j a i v) : H.X.Writes e := by
  rw [Exec.Writes,acc?,h]; rfl

theorem Stored.thread (h : H.Stored e t j a i v) : H.X.thOf e = some t := by
  rw [thOf,h]

theorem Stored.before (h : H.Stored e t j a i v) {j' v'}
    (g : H.Stored f t j' a i v') (lt : j < j') : H.X.Cause e f := by
  have ne : e ≠ f := by
    intro eq; subst f
    exact lt.ne (Prod.mk.inj (Event.own.inj (h.symm.trans g)).2.1).2
  exact (BaseCause.of_po_acc (H.po h g (.inl lt)) h g).cause ne
    (proxy_own h) (proxy_own g) (by rw [address,address,h,g]; rfl)

theorem Stored.unique (h : H.Stored e t j a i v)
    (g : H.Stored f t j a i v) {y : Ev Location}
    (rec : (H.runs t)[j]? = some ⟨[[y]],[]⟩) : e = f := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {d : H.E} (hd : H.Stored d t j a i v) : name d = .own t j 0 0 := by
    obtain ⟨m,k,eq,hname,ho⟩ := Prog.own_name hn hd
    obtain rfl : j = m := (Prod.mk.inj eq).2
    rw [ownAt,rec] at ho
    cases k
    · exact hname
    · simp at ho
  exact inj ((one h).trans (one g).symm)

theorem Stored.walk_record (h : H.Stored e t j a i v) (ht : t.1.val%3 = 0) :
    ∃ y, (H.runs t)[j]? = some ⟨[[y]],[]⟩ := by
  obtain ⟨P⟩ := H.of_issued t (Initial (S:=S) (calls (t.1.val/3)) t)
  obtain ⟨l,rs,_,path,_,ev,_⟩ := H.events ht (T:=P.toTrack) P.start
  have ha := P.walk_exact ht
  obtain ⟨mem,_⟩ := P.observed ha h path
  rw [P.agree j (ha.seen h)]
  have hx := ev _ _ mem
  generalize P.recd j = r at hx ⊢
  cases hx with
  | input h =>
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
    exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

def LastStore (H : History S programs n calls) (t : S.Thread) (a : Tensor) (i v : Nat) (e : H.E) :=
  (∃ j, H.Stored e t j a i v) ∧
    ∀ f j, H.Stored f t j a i v → f ≠ e → H.X.Cause f e

theorem latest (issued : ∃ e j, H.Stored e t j a i v)
    (one : ∀ e j, H.Stored e t j a i v → ∃ y, (H.runs t)[j]? = some ⟨[[y]],[]⟩) :
    ∃ e, H.LastStore t a i v e := by
  classical
  let P := fun m => ∃ f, H.Stored f t m a i v
  have bound {m} (h : P m) : m ≤ (H.runs t).length := by
    obtain ⟨f,hf⟩ := h
    obtain ⟨_,hr⟩ := one f m hf
    exact (List.getElem?_eq_some_iff.mp hr).1.le
  obtain ⟨e,j,h⟩ := issued
  let l := Nat.findGreatest P (H.runs t).length
  have p : P j := ⟨e,h⟩
  obtain ⟨w,hw⟩ := (show P l from Nat.findGreatest_spec (P:=P) (bound p) p)
  refine ⟨w,⟨l,hw⟩,?_⟩
  intro f m hf hn
  have p' : P m := ⟨f,hf⟩
  have le : m ≤ l := Nat.le_findGreatest (bound p') p'
  rcases le.lt_or_eq with lt|rfl
  · exact hf.before hw lt
  obtain ⟨_,hr⟩ := one f _ hf
  exact (hn (hf.unique hw hr)).elim

theorem walk_lane (H : History S programs n calls) {s b : Nat}
    (hs : s < n) (hb : b < (calls s).size) :
    ∃ t : S.Thread, t.1.val = 3*s ∧ request t = b := by
  let κ : Fin S.launches.length := ⟨3*s,by rw [H.stream.1]; omega⟩
  have g : κ.val%3 = 0 := by dsimp [κ]; omega
  have hb' : b/32 < S.launches[κ].ℓ.nctas := by
    change _ < PTX.vol _
    rw [(H.walk_shape g).1,show κ.val/3 = s by dsimp [κ]; omega]
    simp only [PTX.vol,Nat.mul_one]
    omega
  have hu : b%32 < S.launches[κ].ℓ.nthreads := by
    change _ < PTX.vol _
    rw [(H.walk_shape g).2.1]
    exact Nat.mod_lt _ (by decide)
  exact ⟨⟨κ,⟨_,hb'⟩,⟨_,hu⟩⟩,rfl,by simp only [request]; omega⟩

theorem walk_ext (H : History S programs n calls) (ht : t.1.val%3 = 0)
    (hu : u.1.val%3 = 0) (same : t.1.val/3 = u.1.val/3) (req : request t = request u) :
    t = u := by
  have := ((H.thread_lt t).1 ht).2
  have := ((H.thread_lt u).1 hu).2
  unfold request at req
  exact AllReduce.thread_ext (by omega) (by omega) (by omega)

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.latest
