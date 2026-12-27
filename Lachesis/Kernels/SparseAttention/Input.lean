import Kernels.SparseAttention.Box
import Kernels.SparseAttention.Load

/-! # The count and the physical table

The sparse kernel uses a scalar address for the count. The slot index
can occur in scalar, four-wide or eight-wide reads. In each case the
address must be aligned to the entire vector. -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def parFp (o w : Nat) : List Loc :=
  (List.range w).map fun i => .byte (parName 0) none (o+i)

def Tree.param (k : KLaunch) (o w : Nat) : Tree → Tree :=
  fixed w [parFp o w] fun _ => field k o w

def wordsAt (k : KLaunch) (a w n : Nat) :=
  (List.range n).map fun j => (List.range w).map fun i => Box.hostAt k (a+j*w+i)

theorem Setup.words (h : Setup k d) (t : Thread k) {a w n : Nat} (which : Arr)
    (ha : which.addr k ≤ a) (hb : a+w*n ≤ which.addr k + which.size k)
    (hp : 0 < w*n) (hal : a % (w*n) = 0) :
    (env k d t).elems (.sp .global) w n a = some (wordsAt k a w n) := by
  have hl : ((env k d t).locate (.sp .global) (w*n) a).isSome := by
    obtain ⟨A,hA,hp',hn⟩ := h.host.buffers which
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hA
    rw [h.global,Front.allocLoc_eq k hi (n := a) (by omega) (by omega) hal (by omega)
      fun j B hB hne => h.admits.apart j i B A hB hi hne]
    rfl
  simp only [Env.elems,hl,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_all fun j hj => mapM_all fun i hi => Box.global h t which ?_
  rw [List.mem_range] at hj hi
  have := Nat.mul_le_mul_left w hj
  rw [Nat.mul_succ] at this
  rw [Nat.mul_comm j]
  omega

def Tree.nc (w : Nat) (ls : List (List Loc)) (xs : Nat → Nat) (q : Tree) : Tree :=
  .ask { effect := fun _ u _ r =>
           r = ⟨[ls.zipIdx.map fun (l,j) => .acc ⟨l,.nc (u.own j)⟩],[]⟩
         check := fun u p => ∀ j < ls.length, values w u p j = xs j } fun _ _ => q

def Tree.length (k : KLaunch) (r : Nat) :=
  nc 4 (wordsAt k (Arr.len.addr k + 4*r) 4 1) (fun _ => count k r)

def Tree.slots (k : KLaunch) (r i n : Nat) :=
  nc 4 (wordsAt k (Arr.ids.addr k + 4*(2048*r+i)) 4 n) (fun j => slot k r (i+j))

def Tree.pairs (k : KLaunch) (r i : Nat) :=
  nc 8 (wordsAt k (Arr.ids.addr k + 4*(2048*r+i)) 8 4)
    (fun j => slot k r (i+2*j) + 2^32 * slot k r (i+2*j+1))

namespace Walk
variable {pc m n : Nat} {b : Regs} {q : Tree}

theorem param (h : Setup k d) {o w x : Nat} {a : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .ld .weak (.sp .param) w [x] a))
    (ha : opd 0 b a = some (2^18+o))
    (fit : o+w ≤ 152 ∧ 0 < w ∧ o%w = 0 ∧ 8%w = 0)
    (cont : Walk (env k d t) n (pc+1) m ((x,field k o w)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.param k o w q) := by
  refine fixed h hp hc ha ?_ cont
  rw [List.length_singleton,Env.elems_one]
  have hx := h.parBytes t (i := 0) (pars[0]'(by decide)) rfl (o := o) (n := w)
    fit.1 fit.2.1 fit.2.2.1 fit.2.2.2
  exact congrArg (Option.map fun l => [l]) hx

theorem nc (h : Setup k d) {w : Nat} {ds : List Nat} {a : Nat} {addr : Src Nat}
    {ls : List (List Loc)} {xs : Nat → Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .ldNc w ds addr))
    (ha : opd 0 b addr = some a) (hb : (env k d t).elems (.sp .global) w ds.length a = some ls)
    (cont : Walk (env k d t) n (pc+1) m (put b ds xs) q) :
    Walk (env k d t) (n+1) pc m b (Tree.nc w ls xs q) := by
  refine issue (h.ofText t) hp hc ?_ ?_
  · intro s hs
    refine ⟨.all, .all, ?_⟩
    simp only [Instr.step, loadStep, hs.kn.opd (h.ofText t) ha, hb, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    exact ⟨_, _, rfl, rfl⟩
  intro s r z u p hs step
  simp only [Instr.step, loadStep, hs.kn.opd (h.ofText t) ha, hb, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at step
  obtain ⟨rfl, rfl⟩ := step
  have post := (sets (values w u p) ds.zipIdx hs).next
  refine ⟨rfl, fun _ herr => ⟨post.mt,?_⟩⟩
  suffices Walk (env k d t) n (pc+1) m (put b ds (values w u p)) q from this _ post
  have he : put b ds (values w u p) = put b ds xs := by
    have hl := elems_length hb
    suffices ∀ (rs : List (Nat × Nat)), (∀ x ∈ rs, x.2 < ls.length) → ∀ b : Regs,
        rs.foldl (fun ys r => (r.1, values w u p r.2) :: ys) b =
        rs.foldl (fun ys r => (r.1, xs r.2) :: ys) b from
      this ds.zipIdx (fun x hx => by simpa [hl] using (List.mem_zipIdx' hx).1) b
    intro rs
    induction rs with
    | nil => intros; rfl
    | cons x rs ih =>
      intro hx b
      simp only [List.foldl_cons, herr _ (hx x (.head _))]
      exact ih (fun r hr => hx r (.tail _ hr)) _
  rw [he]
  exact cont

theorem length (h : Setup k d) {r x : Nat} {a : Src Nat} (hr : r < rows k)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.ldNc 4 [x] a))
    (ha : opd 0 b a = some (Arr.len.addr k + 4*r))
    (cont : Walk (env k d t) n (pc+1) m ((x,count k r)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.length k r q) := by
  refine nc h hp hc ha (h.words t .len (by omega) ?_ (by simp) ?_) cont
  · simp only [Arr.size,List.length_singleton]; omega
  · have : 4 ∣ Arr.len.addr k := h.host.aligned .len
    rw [List.length_singleton]; omega

theorem slots (h : Setup k d) {r i : Nat} {ds : List Nat} {a : Src Nat}
    (hr : r < rows k) (hi : i+ds.length ≤ 2048) (hal : i % ds.length = 0)
    (hlen : ds.length = 1 ∨ ds.length = 4)
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.ldNc 4 ds a))
    (ha : opd 0 b a = some (Arr.ids.addr k + 4*(2048*r+i)))
    (cont : Walk (env k d t) n (pc+1) m (put b ds (fun j => slot k r (i+j))) q) :
    Walk (env k d t) (n+1) pc m b (Tree.slots k r i ds.length q) := by
  refine nc h hp hc ha (h.words t .ids (by omega) ?_ (by omega) ?_) cont
  · simp only [Arr.size]; omega
  · have : 32 ∣ Arr.ids.addr k := h.host.aligned .ids
    rcases hlen with h1 | h4
    · rw [h1]; omega
    · rw [h4] at hal ⊢; omega

theorem pairs (h : Setup k d) {r i x y z v : Nat} {a : Src Nat}
    (hr : r < rows k) (hi : i+8 ≤ 2048) (hal : i%8 = 0)
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.ldNc 8 [x,y,z,v] a))
    (ha : opd 0 b a = some (Arr.ids.addr k + 4*(2048*r+i)))
    (cont : Walk (env k d t) n (pc+1) m (put b [x,y,z,v] (fun j =>
      slot k r (i+2*j) + 2^32 * slot k r (i+2*j+1))) q) :
    Walk (env k d t) (n+1) pc m b (Tree.pairs k r i q) := by
  refine nc h hp hc ha (h.words t .ids (by omega) ?_ (by simp) ?_) cont
  · simp only [Arr.size,List.length_cons,List.length_nil]; omega
  · have : 32 ∣ Arr.ids.addr k := h.host.aligned .ids
    simp only [List.length_cons,List.length_nil]; omega

end Walk
end Lachesis.SparseAttention
