import Kernels.SparseAttention.PrologueDefs
import Kernels.SparseAttention.Sync

/-! # Initializing the two banks of barriers

Warp zero's elected lane also prefetches the four maps. Warp one's lane
sets up three ring stages and the barriers reused on every tile or row.
Each initializing lane fences its stores before joining the CTA. -/

namespace Lachesis.SparseAttention
open Front Flow

def controlWords : List (Nat × MbCount) :=
  [(229400,⟨1, by decide⟩), (229416,⟨1, by decide⟩),
   (229408,⟨1, by decide⟩), (229424,⟨1, by decide⟩),
   (229624,⟨1, by decide⟩), (229632,⟨330, by decide⟩)]

def pipelineWords : List (Nat × MbCount) :=
  ((List.range 3).flatMap fun i =>
    [(229432+8*i,⟨1, by decide⟩), (229464+8*i,⟨1, by decide⟩),
     (229488+16*i,⟨1, by decide⟩), (229496+16*i,⟨1, by decide⟩),
     (229576+8*i,⟨8, by decide⟩), (229600+8*i,⟨128, by decide⟩)]) ++
  [(229544,⟨128, by decide⟩), (229552,⟨128, by decide⟩),
   (229456,⟨1, by decide⟩), (229536,⟨64, by decide⟩),
   (229560,⟨128, by decide⟩), (229568,⟨4, by decide⟩)]

variable {k : KLaunch} {d : KDecoded}

def Tree.initialize (c : Nat) (words : List (Nat × MbCount)) (q : Tree) : Tree :=
  words.foldr (fun w => init c w.1 w.2) (fence (.restricted .mbarInit) q)

def Tree.publish (t : Thread k) (pc : Nat) (words : List (Nat × MbCount)) (q : Tree) : Tree :=
  elect t pc (if elected t then Tree.initialize t.1 words q else q)

namespace Walk
variable {t : Thread k} {n pc m : Nat} {b : Regs} {q : Tree}

private theorem prefetch (h : Setup k d) {src : Src Nat} {a : Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none, .prefetchMap src))
    (ha : opd 0 b src = some a)
    (hm : (((descriptors k (Arr.q.addr k) (Arr.kv.addr k) (Arr.out.addr k)).map
      fun p => (place p.1, p.2)).lookup a).isSome = true)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b q := by
  have good : ((env k d t).tmap a).isSome = true := by
    change (k.maps.lookup a).isSome = true
    rw [h.host.maps, hm]
  have step : ∀ s, At (fun _ => True) s pc m b → ∀ u v,
      Instr.step (env k d t) s u v (.prefetchMap src) = some (⟨[],[]⟩,s.adv) := by
    intro s hs u v
    simp only [Instr.step, hs.kn.opd (h.ofText t) ha, Option.bind_eq_bind, Option.bind_some,
      guard, good, true_or, ↓reduceIte]
    rfl
  refine Go.silent (pc' := pc+1) (h.ofText t) hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,hv⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans hv))
  exact ⟨rfl,_,hs.next,cont⟩

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

private theorem initControl (h : Setup k d)
    (cont : Walk (env k d t) n 125 3 (common t) q) :
    Walk (env k d t) (n+29) 22 3 (common t) (Tree.initialize t.1 controlWords q) := by
  have ht := h.ofText t
  repeat' first
    | refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    | refine prefetch h rfl rfl rfl rfl ?_
    | refine init h rfl rfl rfl rfl (by decide +kernel) ?_
    | refine fence h rfl rfl ?_
    | refine Go.jump ht rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

private theorem initPipeline (h : Setup k d)
    (cont : Walk (env k d t) n 125 3 (common t) q) :
    Walk (env k d t) (n+56) 59 3 (common t) (Tree.initialize t.1 pipelineWords q) := by
  have ht := h.ofText t
  repeat' first
    | refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    | refine init h rfl rfl rfl rfl (by decide +kernel) ?_
    | refine fence h rfl rfl ?_
    | refine Go.jump ht rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

/-- The same eight instructions implement the election and branch
for each bank, with different registers and target offsets. -/
theorem publish (h : Setup k d)
    (cont : Walk (env k d t) n 125 3 (common t) q) :
    Walk (env k d t) (n+37) 14 2 (common t) (Tree.publish t 17 controlWords q) ∧
    Walk (env k d t) (n+64) 51 2 (common t) (Tree.publish t 54 pipelineWords q) := by
  have ht := h.ofText t
  constructor
  all_goals
    unfold Tree.publish
    iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine elect h rfl rfl rfl rfl ?_
    by_cases win : elected t
    · rw [ite_eq_left win]
      refine Go.aluYes ht rfl rfl rfl rfl rfl rfl rfl
        (show (if elected t then 1 else 0) ≠ 0 by rw [ite_eq_left win]; decide) ?_
      iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
      refine Go.past ht rfl rfl rfl rfl ?_
      first | refine Go.sel ?_ (initControl h cont) | refine Go.sel ?_ (initPipeline h cont)
      repeat' first | refine And.intro rfl ?_ | exact True.intro
    · rw [ite_eq_right win]
      refine Go.aluNo ht rfl rfl rfl (show (if elected t then 1 else 0) = 0 from ite_eq_right win) ?_
      iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
      refine Go.taken ht rfl rfl rfl (show 1 ≠ 0 by decide) ?_
      refine Go.mono (Go.sel ?_ cont) (by omega)
      repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.publish
