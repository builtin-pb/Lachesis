import Kernels.SparseAttention.Sync
import Proofs.Kit.Lines

/-! # Vector loads and stores

The continuation can use a datum directly from the read, or rely
on a specified answer for a read controlling later actions. -/

namespace Lachesis.SparseAttention
open Front Flow

def values (w : Nat) (u : Told) (p : Pick) (j : Nat) :=
  (u.own j).loaded w (p.num j)

def put (b : Regs) (ds : List Nat) (xs : Nat → Nat) :=
  ds.zipIdx.foldl (fun b r => (r.1, xs r.2) :: b) b

def Tree.read (ls : List (List Loc)) (check : Told → Pick → Prop) : Action where
  effect _ u _ r :=
    r = ⟨[ls.zipIdx.map fun (l, j) => .acc ⟨l, .read .weak .ret (u.own j)⟩], []⟩
  check := check

def Tree.fixed (w : Nat) (ls : List (List Loc)) (xs : Nat → Nat) (q : Tree) : Tree :=
  .ask (read ls fun u p => ∀ j < ls.length, values w u p j = xs j) fun _ _ => q

def Tree.store (w : Nat) (ls : List (List Loc)) (vs : List Nat) : Tree → Tree :=
  record none fun _ =>
    ⟨[(ls.zip vs).map fun (l, v) => .acc ⟨l, .write .weak (v % 2 ^ (8 * w))⟩], []⟩

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s : State} {pc n m : Nat} {b : Regs}
  {w a : Nat} {addr : Src Nat} {sp : Win} {ds : List Nat} {ls : List (List Loc)}
  {q : Tree}

theorem sets (xs : Nat → Nat) (rs : List (Nat × Nat)) (hs : At (fun _ => True) s pc m b) :
    At (fun _ => True) (rs.foldl (fun s r => s.set r.1 (xs r.2)) s) pc m
      (rs.foldl (fun b r => (r.1, xs r.2) :: b) b) := by
  induction rs generalizing s b with
  | nil => exact hs
  | cons r rs ih => exact ih (hs.set _ _)

theorem load (h : Setup k d) {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .ld .weak sp w ds addr))
    (ha : opd 0 b addr = some a) (hb : (env k d t).elems sp w ds.length a = some ls)
    (cont : ∀ u p, check u p → Walk (env k d t) n (pc+1) m (put b ds (values w u p)) (next u p)) :
    Walk (env k d t) (n+1) pc m b (.ask (Tree.read ls check) next) := by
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
  exact ⟨rfl, fun _ hcheck => ⟨post.mt, cont u p hcheck _ post⟩⟩

theorem fixed (h : Setup k d) {xs : Nat → Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .ld .weak sp w ds addr))
    (ha : opd 0 b addr = some a) (hb : (env k d t).elems sp w ds.length a = some ls)
    (cont : Walk (env k d t) n (pc+1) m (put b ds xs) q) :
    Walk (env k d t) (n+1) pc m b (Tree.fixed w ls xs q) := by
  refine load h hp hc ha hb ?_
  intro u p herr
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

theorem store (h : Setup k d) {srcs : List (Src Nat)} {vs : List Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .st .weak sp w addr srcs))
    (ha : opd 0 b addr = some a) (hv : vals 0 b srcs = some vs)
    (hb : (env k d t).elems sp w srcs.length a = some ls)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.store w ls vs q) := by
  refine record h (after := fun _ _ s => s.adv) hp hc ?_ (fun _ _ _ hs => ⟨_, hs.next, cont⟩)
  intro s hs u p
  simp only [Instr.step, hs.kn.opd (h.ofText t) ha, hs.kn.opds (h.ofText t) hv, hb,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end Walk
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.fixed
#print axioms Lachesis.SparseAttention.Walk.store
