import Kernels.SparseAttention.Meet
import Proofs.Kit.Matrix.Cells

/-! # Tensor Memory loads and stores

These meetings have their own asynchronous unit. The issue comes before
the offer even on the failure path. Each result is the same indexed
reply as the one in that unit. -/

namespace Lachesis.SparseAttention
open Front Flow

variable {k : KLaunch} {d : KDecoded}

namespace Tree

def transfer (t : Thread k) (pc a : Nat) (op : AsyncOp)
    (accesses : Told → List (Access Loc Nat .unit)) (check : Told → Pick → Prop) : Action where
  effect m u _ r :=
    let mt := meetRecord t m pc a false (ArgOk a u.ins) [] true u
    r = ⟨[.issue op] :: mt.own, [accesses u]⟩
  check := check
  meets := 1

def tcRead (t : Thread k) (pc a : Nat) (ls : List Loc) (check : Told → Pick → Prop) : Action :=
  transfer t pc a .tcLd (fun u => ls.zipIdx.map fun (l,j) =>
    ⟨[l],.read .weak (.feed .tmem) (u.unit 0 j)⟩) check

def tcStore (t : Thread k) (pc a : Nat) (ls : List Loc) (xs : List Nat) (q : Tree) : Tree :=
  .ask (transfer t pc a .tcSt (fun _ =>
    (ls.zip (xs.flatMap (tcUnpack false))).map fun (l,x) => ⟨[l],.write .weak x⟩)
    (fun _ _ => True)) fun _ _ => q

end Tree

def tcValues (n : Nat) (u : Told) (v : Pick) :=
  (List.range n).map fun j => (u.unit 0 j).loaded 4 (v.num j)

namespace Walk
variable {t : Thread k} {pc m n : Nat} {b : Regs} {q : Tree}

theorem install (rs : Regs) {s : State} (hs : At (fun _ => True) s pc m b) :
    At (fun _ => True) (rs.foldl (fun z r => z.set r.1 r.2) s) pc m (rs.reverse ++ b) := by
  induction rs generalizing s b with
  | nil => exact hs
  | cons r rs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons]
    exact ih (hs.set r.1 r.2)

private theorem transfer (h : Setup k d) {i : Instr Nat} {a : Nat} {op : AsyncOp}
    {accesses : Told → List (Access Loc Nat .unit)}
    {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    {after : State → Told → Pick → State}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,i))
    (hk : i.mask = some (.imm full))
    (step : ∀ s, At (fun _ => True) s pc m b → ∀ u v, Instr.step (env k d t) s u v i =
      tcIssue (env k d t) s i a u v op (accesses u) (after s u v))
    (cont : ∀ s u v, At (fun _ => True) s pc m b → check u v →
      ∃ b', At (fun _ => True) (after s u v) pc m b' ∧
        Walk (env k d t) n (pc+1) (m+1) b' (next u v)) :
    Walk (env k d t) (n+1) pc m b (.ask (Tree.transfer t pc a op accesses check) next) := by
  refine issue (h.ofText t) hp hc ?_ ?_
  · intro s hs
    obtain ⟨r,z,hr⟩ := meet_can (d := d) (t := t) (s := s) (arg := a) (ord := false)
      (ok := ArgOk a Told.all.ins) (u := .all) (v := .all) (tail := [])
      (after := some (after s .all .all)) hk rfl
    refine ⟨.all,.all,⟨[.issue op] :: r.own,[accesses .all]⟩,z,?_⟩
    simp only [step s hs,tcIssue,hr,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  intro s r z u v hs hv
  rw [step s hs] at hv
  obtain ⟨⟨y,w⟩,hy,hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hv)
  obtain ⟨ry,sy⟩ := meet_result h hs hk rfl hy
  refine ⟨?_,fun pass good => ?_⟩
  · subst y; rfl
  obtain ⟨x,hx,rfl⟩ := sy pass
  cases hx
  obtain ⟨_,h',go⟩ := cont s u v hs good
  exact ⟨rfl,go _ ⟨h'.next.pc,rfl,h'.kn,trivial⟩⟩

variable {sh : TcShape} {src : Src Nat} {addr off half : Nat} {ls : List Loc}

theorem tcLd (h : Setup k d) {ds : List Nat} {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.tcLd sh false ds src off half))
    (ha : opd 0 b src = some addr)
    (hl : (env k d t).tcCells sh false ds.length (tmemAt addr 0 off) half = some ls)
    (cont : ∀ u v, check u v → Walk (env k d t) n (pc+1) (m+1)
      ((ds.zip (tcValues ls.length u v)).reverse ++ b) (next u v)) :
    Walk (env k d t) (n+1) pc m b (.ask (Tree.tcRead t pc (tmemAt addr 0 off) ls check) next) := by
  refine transfer h (after := fun s u v =>
    (ds.zip (tcValues ls.length u v)).foldl (fun z r => z.set r.1 r.2) s) hp hc rfl ?_ ?_
  · intro s hs u v
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,hl,Option.bind_eq_bind,
      Option.bind_some,tcPack,tcValues]
  · intro s u v hs good
    exact ⟨_,install _ hs,cont u v good⟩

theorem tcSt (h : Setup k d) {args : List (Src Nat)} {xs : List Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.tcSt sh false src off half args))
    (ha : opd 0 b src = some addr) (hv : vals 0 b args = some xs)
    (hl : (env k d t).tcCells sh false args.length (tmemAt addr 0 off) half = some ls)
    (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.tcStore t pc (tmemAt addr 0 off) ls xs q) := by
  refine transfer h (after := fun s _ _ => s) hp hc rfl ?_ (fun _ _ _ hs _ => ⟨_,hs,cont⟩)
  intro s hs u v
  simp only [Instr.step,hs.kn.opd (h.ofText t) ha,hl,hs.kn.opds (h.ofText t) hv,
    Option.bind_eq_bind,Option.bind_some]

end Walk
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.tcLd
#print axioms Lachesis.SparseAttention.Walk.tcSt
