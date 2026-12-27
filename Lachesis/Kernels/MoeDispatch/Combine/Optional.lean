import Kernels.MoeDispatch.Combine.Source
import Proofs.Kit.Flow.Arith

/-! # Optional source

Each of the eight guards skips exactly three instructions. The join
keeps the loaded words when present, otherwise the initialized zeros.
The two temporaries live only on the loading path. -/

namespace Lachesis.Dispatch.Combine.Long
open Front Lachesis.Flow
open AllReduce (Track Record Location reply)

private theorem shadow {b : Regs} {x y r v a d : Nat} (hx : b.lookup x = none)
    (hy : b.lookup y = none) (l : Regs) (h : (l ++ b).lookup r = some v) :
    (l ++ (y,d)::(x,a)::b).lookup r = some v := by
  induction l with
  | nil =>
    change b.lookup r = some v at h
    have ex : r ≠ x := fun he => by rw [he,hx] at h; contradiction
    have ey : r ≠ y := fun he => by rw [he,hy] at h; contradiction
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ex,beq_eq_false_iff_ne.mpr ey,h]
  | cons e l ih =>
    obtain ⟨u,w⟩ := e
    simp only [List.cons_append,List.lookup_cons] at h ⊢
    split at h <;> simp_all

private theorem repeat_known {s : State} {b : Regs} {x v : Nat}
    (h : Knows s b) (hx : s.regs x = some v) : Knows s ((x,v)::b) := by
  intro r w hr
  rw [List.lookup_cons] at hr
  split at hr
  · rename_i eq
    rw [beq_iff_eq.mp eq]
    exact hx.trans hr
  exact h hr

def word (n k : Nat) (f : Fetch) (w : Nat) : Nat :=
  if k < n then reply f.told f.pick w else 0

def clock (i n k pc : Nat) := i + (pc-222-3*k) + 3*min k n

variable {C : Calls} {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {j r a k i pc m y z x w ptr tmp pred : Nat}
    {b : Regs} {rs : List (Nat × Record)} {d : Rows} {op : Src Reg} {α β : Src Reg}

set_option maxRecDepth 5000
set_option maxHeartbeats 800000

theorem optional (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hd : d.Valid (C.slots j)) (hs : Sources good t.1.val t.2.1.val C j r d)
    (hn : 2 < d.count) (ha : a < 896)
    (p : T.Walk i (clock i d.count k pc) pc m b rs)
    (pos : pc = 230 + 15*k - (k-5)) (hk : k < 8)
    (lim : Nat.blt (pc+3) Site.combineEnd = true)
    (line₀ : combineText.line pc = (some (pred,true),.bra (pc+4)))
    (line₁ : combineText.line (pc+1) = (none,.ld .weak (.sp .shared) 8 [ptr] op))
    (line₂ : combineText.line (pc+2) = (none,.alu (.add 64) tmp [α,β]))
    (line₃ : combineText.line (pc+3) = (none,.ld .weak .generic 4 [x,y,z,w] (.disp tmp 64 0)))
    (test : b.lookup pred = some (ind (d.count ≤ k)))
    (ptr_src : opd 0 b op = some (1024+8*k))
    (addr_src : ∀ v, vals 0 ((ptr,v)::b) [α,β] = some [v,16*a])
    (zero : Keeps b [(x,0),(y,0),(z,0),(w,0)])
    (free₁ : b.lookup ptr = none) (free₂ : b.lookup tmp = none) :
    ∃ f, T.Walk i (clock i d.count (k+1) (pc+4)) (pc+4) m
      ((w,word d.count k f 3)::(z,word d.count k f 2)::
       (y,word d.count k f 1)::(x,word d.count k f 0)::b)
      (rs ++ if k < d.count then pull t.1.val t.2.1.val C j r d a i k f else []) := by
  have lt := Nat.blt_eq.mp lim
  have p := p.branch h (Nat.blt_eq.mpr (by omega)) line₀ test
  by_cases live : k < d.count
  · rw [ite_eq_left (ind_zero (by omega))] at p
    have p := fetch_ptr H h hc hr hj hd hs live p (Nat.blt_eq.mpr (by omega)) line₁ ptr_src
    let v := pointer C j r d k
    have hv := (read_address H t hr hj hd live ha).1
    have p := p.alu (w:=v+16*a) h (Nat.blt_eq.mpr (by omega)) line₂ (addr_src v) rfl rfl
      (Nat.mod_eq_of_lt hv)
    obtain ⟨f,p⟩ := fetch_vec H h hr hj hd live ha p lim line₃
      (by simpa [opd,v] using ofInt_nat hv)
    rw [List.append_assoc] at p
    have he : readAt d.count k i = clock i d.count k pc + 1 := by
      unfold readAt clock
      split_ifs <;> omega
    have he' : clock i d.count (k+1) (pc+4) = clock i d.count k pc + 4 := by
      unfold clock; omega
    refine ⟨f,?_⟩
    simp only [word,live,↓reduceIte,pull,he,gap,show ¬d.count ≤ 2 by omega,false_and,he']
    refine ⟨p.path,p.here.pc,p.here.mt,?_,trivial⟩
    intro a d h
    exact p.here.kn (shadow free₁ free₂
      [(w,reply f.told f.pick 3),(z,reply f.told f.pick 2),
       (y,reply f.told f.pick 1),(x,reply f.told f.pick 0)] h)
  · rw [ite_eq_right (ind_ne.mpr (by omega))] at p
    have he : clock i d.count (k+1) (pc+4) = clock i d.count k pc + 1 := by
      unfold clock; omega
    refine ⟨.zero,?_⟩
    simp only [word,live,↓reduceIte,List.append_nil,he]
    refine ⟨p.path,p.here.pc,p.here.mt,?_,trivial⟩
    exact repeat_known (repeat_known (repeat_known (repeat_known p.here.kn
      (p.here.kn zero.1)) (p.here.kn zero.2.1)) (p.here.kn zero.2.2.1)) (p.here.kn zero.2.2.2.1)

end Lachesis.Dispatch.Combine.Long
