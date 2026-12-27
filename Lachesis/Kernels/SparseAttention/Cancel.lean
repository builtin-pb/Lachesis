import Kernels.SparseAttention.Load

/-!
# The scheduler's request and the readers' replies

The scheduler chooses a raw 16-byte reply at issue. All 330 readers
check their single load against that same word. The launch determines
which replies are legal. Within this one-dimensional grid the first
CTA's x coordinate is exactly the next row.
-/

namespace Lachesis.SparseAttention
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- One reply per job, with a final failed request. A successful
request names the next row. The first row is the CTA's own. -/
inductive Jobs (k : KLaunch) : Nat → List Nat → Prop
  | stop {r raw : Nat} (width : raw < 2^128) (answer : clcAnswer k.clusters raw = some none) :
      Jobs k r [raw]
  | next {r raw j : Nat} {rest : List Nat} (width : raw < 2^128)
      (answer : clcAnswer k.clusters raw = some (some j)) (valid : j < rows k)
      (tail : Jobs k j rest) : Jobs k r (raw::rest)

namespace Tree

def exit : Tree := record none (fun _ => ⟨[[.exit]], []⟩) .done

/-- PC 2983. The unit pays the debt of the expect at PC 2985. -/
def request (c phase : Nat) (q : Tree) : Tree :=
  .ask { tick := some (.arrive 229624 phase 1)
         effect := fun _ u v r => r =
           ⟨[[.issue (.tryCancel (v.num 0))]],
             [[⟨smBytesAt c 230688 16, .write .weak (v.num 0)⟩,
               .signal (mb c 229624) (.mb 0 (-16)) (u.unit 0 0)]]⟩ } fun _ _ => q

/-- The full word must have completed this phase. The acknowledgment
belongs to that phase on the return word. -/
def response (c phase seat raw : Nat) (q : Tree) : Tree :=
  wait c 229624 (phase+1) <|
    fixed 16 [smBytesAt c 230688 16] (fun _ => raw) <|
      arrive c 229632 phase seat 0 q

end Tree

namespace Setup

theorem replyBytes (h : Setup k d) (t : Thread k) :
    (env k d t).bytes (.sp .shared) 16 16 (adr 230688) = some (smBytesAt t.1 230688 16) :=
  h.bytesOwn t (.inl rfl) (by decide) (by decide) (by decide) (by decide)

theorem answer_yes (h : Setup k d) {raw r : Nat}
    (e : clcAnswer k.clusters raw = some (some r)) :
    raw.testBit 64 = true ∧ bits raw 0 32 = r ∧ bits raw 32 16 = 0 ∧
      bits raw 48 16 = 0 ∧ r < rows k := by
  unfold clcAnswer at e
  simp only [clcField, clcSuccess, linearIndex] at e
  split at e
  · cases e
  cases h₀ : raw.testBit 64 <;>
    simp only [h₀, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, reduceCtorEq] at e
  obtain ⟨⟨hx,hy,hz,-⟩,he⟩ := Option.ite_none_right_eq_some.mp e
  simp only [h.host.grid.2] at hy hz
  have ey : bits raw 32 16 = 0 := by omega
  have ez : bits raw 48 16 = 0 := by omega
  simp only [ey, ez, Nat.mul_zero, Nat.add_zero, Option.some.injEq] at he
  exact ⟨rfl, he, ey, ez, he ▸ hx⟩

end Setup

theorem answer_no {K : Clusters} {raw : Nat} (e : clcAnswer K raw = some none) :
    raw.testBit 64 = false := by
  unfold clcAnswer at e
  simp only [clcField, clcSuccess] at e
  split at e
  · cases e
  cases h₀ : raw.testBit 64
  · rfl
  simp only [h₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
  cases (Option.ite_none_right_eq_some.mp e).2

namespace Walk
variable {n pc m phase raw : Nat} {b : Regs} {q : Tree}

theorem exit (h : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .exit)) :
    Walk (env k d t) (n+2) pc m b Tree.exit := by
  refine issue (h.ofText t) hp hc (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  intro s r z u v hs hv
  cases hv
  have hx : Exited (env k d t) { s with pc := (env k d t).code.length } := by simp [Exited]
  exact ⟨rfl, fun _ _ => ⟨hs.mt, .inl ⟨⟨rfl, hx⟩, Exited.stuck hx⟩⟩⟩

theorem request (h : Setup k d) {a w : Src Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .tryCancel a w false))
    (ha : opd 0 b a = some (adr 230688)) (hw : opd 0 b w = some (adr 229624))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.request t.1 phase q) := by
  have step (s) (hs : At (fun _ => True) s pc m b) (u : Told) (v : Pick) :
      Instr.step (env k d t) s u v (.tryCancel a w false) =
        some (⟨[[.issue (.tryCancel (v.num 0))]],
          [[⟨smBytesAt t.1 230688 16, .write .weak (v.num 0)⟩,
            .signal (mb t.1 229624) (.mb 0 (-16)) (u.unit 0 0)]]⟩, s.adv) := by
    have h₈ := h.word t (o := 229624) (.inl rfl) (by decide)
    simp [Instr.step, hs.kn.opd (h.ofText t) ha, hs.kn.opd (h.ofText t) hw,
      Env.dests, h.replyBytes t, h₈]
  refine issue (h.ofText t) hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  intro s r z u v hs hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans hv))
  exact ⟨rfl, fun _ _ => ⟨hs.next.mt, cont _ hs.next⟩⟩

theorem reply (h : Setup k d) {a : Src Nat} {x : Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .ld .weak (.sp .shared) 16 [x] a))
    (ha : opd 0 b a = some (adr 230688))
    (cont : Walk (env k d t) n (pc+1) m ((x,raw)::b) q) :
    Walk (env k d t) (n+1) pc m b (Tree.fixed 16 [smBytesAt t.1 230688 16] (fun _ => raw) q) := by
  refine fixed h hp hc ha ?_ cont
  rw [List.length_singleton, Env.elems_one, h.replyBytes t]
  rfl

theorem query (h : Setup k d) {x : Nat} {a : Src Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .clcQuery x a 64 none))
    (ha : opd 0 b a = some raw)
    (cont : Walk (env k d t) n (pc+1) m ((x,(raw.testBit 64).toNat)::b) q) :
    Walk (env k d t) (n+1) pc m b q := by
  have step (s) (hs : At (fun _ => True) s pc m b) (u : Told) (v : Pick) :
      Instr.step (env k d t) s u v (.clcQuery x a 64 none) =
        some (⟨[], []⟩, (s.set x (raw.testBit 64).toNat).adv) := by
    simp only [Instr.step, hs.kn.opd (h.ofText t) ha, Option.bind_eq_bind, Option.bind_some]
    rfl
  refine Go.silent (pc' := pc+1) (h.ofText t) hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,hv⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans hv))
  exact ⟨rfl, _, (hs.set _ _).next, cont⟩

theorem coordinate (h : Setup k d) {x g pos len y : Nat} {a : Src Nat}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (some (g,true), .clcQuery x a 64 (some (pos,len))))
    (hg : b.lookup g = some 1) (ha : opd 0 b a = some raw)
    (hb : raw.testBit 64 = true) (he : bits raw pos len = y)
    (cont : Walk (env k d t) n (pc+1) m ((x,y)::b) q) :
    Walk (env k d t) (n+1) pc m b q := by
  have step (s) (hs : At (fun _ => True) s pc m b) (u : Told) (v : Pick) :
      Instr.step (env k d t) s u v (.clcQuery x a 64 (some (pos,len))) =
        some (⟨[], []⟩, (s.set x y).adv) := by
    simp only [Instr.step, hs.kn.opd (h.ofText t) ha, Option.bind_eq_bind, Option.bind_some,
      guard, hb, ↓reduceIte, he]
    rfl
  refine Go.silent (pc' := pc+1) (h.ofText t) hp hc (fun _ hs => by rw [hs.guard hg]; rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,hv⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans hv))
  exact ⟨rfl, _, (hs.set _ _).next, cont⟩

end Walk
end Lachesis.SparseAttention
