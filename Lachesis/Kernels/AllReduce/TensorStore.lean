import Kernels.AllReduce.TensorEvents

/-! # Every output byte has one owner

The exit of the thread writing a covered byte suffices for existence.
This allows a later call to read it even in a prefix. -/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {j r i m b : ℕ}

theorem Covers.memory (h : Covers C j r m b) (hc : Contract C S [text.program,normText.program]) (hr : r < 8) : 16 ≤ m ∧ m%8 = r := by
  obtain ⟨n,x,hn,_,rfl,_⟩ := h
  exact (hc.tensors _ (List.getElem?_eq_some_iff.mp hn).choose _ hr).1 x

namespace History.Tensors
variable {H : History S C} (B : H.Tensors) {e f : H.E} {x : Arr}

theorem output (h : B.store j r x i e) (hb : H.X.In e (byte m b)) :
    Covers C j r m b ∧ Stores H.X (norm j r) e (byte m b) := by
  obtain ⟨hx,a,hw,hni,hl,-⟩ := B.facts h
  obtain ⟨heq,_,hlt⟩ := a.contains hb
  exact ⟨⟨_,x,a.rows,hx,heq,hlt.trans_le a.size⟩,hw,hni,hl,hb⟩

include B in
theorem only (hm : 16 ≤ m) (hw : H.X.Writes e) (hi : ¬H.X.IsInit e) (hb : H.X.In e (byte m b)) :
    ∃ j, ∃ r < 8, Covers C j r m b := by
  obtain ⟨j,r,x,i,hs⟩ := B.writes hm hw hi hb
  exact ⟨j,r,(B.stores hs).1,(B.output hs hb).1⟩

/-- The emitting thread can be recovered using the byte offset. -/
theorem available (hr : r < 8) (hc : Covers C j r m b)
    (exited : ∀ t : S.Thread, t.1.val = norm j r → ∃ q k d, H.X.ev d = .own t q k .exit) :
    ∃ x e, B.store j r x (b/8) e ∧ H.X.In e (byte m b) := by
  obtain ⟨n,x,hn,hx,hm,hb⟩ := hc
  have hl : j < C.rows.length := (List.getElem?_eq_some_iff.mp hn).choose
  have hs : b < 2*7168*n := by rcases hx with rfl|rfl <;> exact hb
  have len := H.contract.calls.2
  let κ : Fin S.launches.length := ⟨norm j r,by unfold norm; omega⟩
  have hκ : κ.val = 16*j+8+r := rfl
  obtain ⟨_,_,hg,ht,_⟩ := H.contract.norming κ (by omega)
  have eq : C.rows.getD (κ.val/16) 0 = n := by
    rw [show κ.val/16=j by omega,List.getD_eq_getElem?_getD,hn]; rfl
  have ha : b / 14336 < S.launches[κ].ℓ.nctas := by
    simp only [KLaunch.nctas,hg,eq,PTX.vol,Nat.mul_one]
    omega
  have hd : b / 16 % 896 < S.launches[κ].ℓ.nthreads := by
    simp only [KLaunch.nthreads,ht,PTX.vol,Nat.mul_one]
    omega
  let t : S.Thread := ⟨κ,⟨b/14336,ha⟩,⟨b/16%896,hd⟩⟩
  obtain ⟨q,k,d,h⟩ := exited t rfl
  obtain ⟨a,s⟩ := B.done hr (j:=j) rfl h x hx (b/8%2) (by omega)
  rw [show 2*(896*t.2.1.val+t.2.2.val)+b/8%2=b/8 by dsimp only [t]; omega] at s
  exact ⟨x,a,s,(B.facts s).2.1.mem hm (by omega) (by omega)⟩

theorem same {y : Arr} {a : ℕ}
    (hs : B.store j r x i e) (ht : B.store j r y a f)
    (he : H.X.In e (byte m b)) (hf : H.X.In f (byte m b)) : e = f := by
  have p := (B.facts hs).2.1
  have q := (B.facts ht).2.1
  obtain rfl := p.same_arr q he hf
  have hi := p.contains he
  have ha := q.contains hf
  obtain rfl : i=a := by omega
  exact B.once hs ht

theorem label (hr : r < 8) (hc : Covers C j r m b) (he : Stores H.X (norm j r) e (byte m b)) :
    ∃ x, B.store j r x (b/8) e := by
  obtain ⟨k,s,x,a,h⟩ := B.writes (hc.memory H.contract hr).1 he.1 he.2.1 he.2.2.2
  obtain ⟨_,p,_,_,hl,_⟩ := B.facts h
  rw [he.2.2.1] at hl
  have ha := p.contains he.2.2.2
  have := p.rank
  unfold norm at hl
  rw [show j=k by omega,show r=s by omega,show b/8=a by omega]
  exact ⟨x,h⟩

include B in
theorem once_of_exits
    (exited : ∀ t : S.Thread, ∃ q k d, H.X.ev d = .own t q k .exit)
    (j r m b : ℕ) (hr : r < 8) (hc : Covers C j r m b) :
    ∃! e, Stores H.X (norm j r) e (byte m b) := by
  obtain ⟨x,e,h,hb⟩ := B.available hr hc (fun t _ => exited t)
  refine ⟨e,(B.output h hb).2,?_⟩
  intro f hf
  obtain ⟨y,p⟩ := B.label hr hc hf
  exact B.same p h hf.2.2.2 hb

private theorem index {p n u : ℕ} (h : (globalBytes m p n)[u]? = some (byte m b)) : p+u = b := by
  have hu : u < n := by simpa using (List.getElem?_eq_some_iff.mp h).choose
  rw [globalBytes.get hu] at h
  exact (Loc.heap.inj (Prod.mk.inj (Option.some.inj h)).2).2

include B in
theorem gives_unique {v w : ℕ} (hr : r < 8) (hc : Covers C j r m b)
    (hv : Gives H.X (norm j r) m b v) (hw : Gives H.X (norm j r) m b w) : v = w := by
  obtain ⟨e,he,i,p,fi,pe,pv⟩ := hv
  obtain ⟨f,hf,k,q,fk,qf,qw⟩ := hw
  obtain ⟨x,s⟩ := B.label hr hc he
  obtain ⟨y,t⟩ := B.label hr hc hf
  obtain rfl := B.same s t he.2.2.2 hf.2.2.2
  have a := (B.facts s).2.1
  rw [a.fp,(a.contains he.2.2.2).1] at fi fk
  obtain rfl := Nat.add_left_cancel ((index fi).trans (index fk).symm)
  obtain rfl := Val.num.inj (pe.symm.trans qf)
  exact pv.symm.trans qw

include B in
theorem unique (j : ℕ) : ∀ r < 8, ∀ x b v w,
    Finds S C H.X j r x b v → Finds S C H.X j r x b w → v = w := by
  intro r hr x b v w hv hw
  rcases hv with ⟨i,hi,hc,hl,hg⟩|⟨ha,hv⟩ <;> rcases hw with ⟨k,hk,hd,hm,hg'⟩|⟨hb,hw⟩
  · rcases lt_trichotomy i k with h|rfl|h
    · exact (hl k h hk hd).elim
    · exact B.gives_unique hr hc hg hg'
    · exact (hm i h hi hc).elim
  · exact (hb i hi hc).elim
  · exact (ha k hk hd).elim
  · exact Option.some.inj (hv.symm.trans hw)

end History.Tensors
end Lachesis.AllReduce
