import Kernels.GatedDelta.MeetTensor

/-! # The two warp MMA shapes

The input registers of A and B form the offer of a lane. C stays local.
We use the model's lane gathering and measured Blackwell dot product,
including the choice for any open result. The only two widths are 8
and 16, both with four f32 accumulators. -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (bf16 f32)
variable {k : KLaunch} {d : KDecoded}

def syncKey (width : Nat) : Numerics.Key :=
  .sync bf16 bf16 f32 16 width false Env.b300

theorem syncPath {width : Nat} (hw : width = 8 ∨ width = 16) :
    (syncKey width).check.toOption = some (Numerics.dot (syncKey width) Numerics.blackwell) := by
  rcases hw with rfl | rfl <;> rfl

def syncOffer (ab : List Nat) : Nat := ab.foldr (fun x z => bits x 0 32 + 2^32*z) 0

def syncWords (e : Env Nat Loc) (width : Nat) (cs : List Nat) (u : Told) (v : Pick) :
    Option (List Nat) :=
  let key := syncKey width
  (mmaSyncOuts e 16 key (Numerics.dot key Numerics.blackwell [] []) cs u.ins).map fun es =>
    es.zipIdx.map fun (x,j) => x.getD (v.num j) % 2^32

def syncRegs (ws : List Nat) : List Nat :=
  (ws.toChunks 1).map fun vs => vs.foldr (fun x hi => cat 32 hi x) 0

def Tree.mmaSync (e : Env Nat Loc) (t : Thread k) (pc width : Nat)
    (ab cs : List Nat) (check : Told → Pick → Prop) : Action :=
  meeting t pc (syncOffer ab) false (fun _ => true) (fun _ _ => [])
    (fun u v => (syncWords e width cs u v).isSome) check

namespace Walk

variable {t : Thread k} {pc m n : Nat} {b : Regs} {width : Nat}
    {ds : List Nat} {as_ bs cs : List (Src Nat)} {ab acc : List Nat}

theorem mmaSync (h : Setup k d) {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.mmaSync 16 width bf16 bf16 f32 false ds as_ bs cs))
    (hw : width = 8 ∨ width = 16)
    (hlen : ds.length = 4 ∧ as_.length = width / 4 ∧ bs.length = width / 8 ∧ cs.length = 4)
    (hab : vals 0 b (as_ ++ bs) = some ab)
    (hacc : vals 0 b cs = some acc)
    (cont : ∀ u v ws, syncWords (env k d t) width acc u v = some ws → check u v →
      Walk (env k d t) n (pc+1) (m+1) ((ds.zip (syncRegs ws)).reverse ++ b) (next u v)) :
    Walk (env k d t) (n+1) pc m b
      (.ask (Tree.mmaSync (env k d t) t pc width ab acc check) next) := by
  refine meet h (after := fun s u v => (syncWords (env k d t) width acc u v).map fun ws =>
    (ds.zip (syncRegs ws)).foldl (fun z r => z.set r.1 r.2) s) hp hc rfl ?_
      (fun _ _ _ => Option.isSome_map) ?_
  · intro s hs u v
    have arch : (env k d t).arch = Env.b300 := h.host.arch
    have lens : ds.length = 16 * 32 / (4 * max 32 32) ∧
        as_.length = 16 * width * 16 / (32 * max 32 16) ∧
        bs.length = width * 16 / (4 * max 32 16) ∧ cs.length = 16 * 32 / (4 * max 32 32) := by
      rcases hw with rfl | rfl <;> exact hlen
    simp only [Instr.step,show (bf16 : Numerics.Elt).bits = 16 from rfl,
      show (f32 : Numerics.Elt).bits = 32 from rfl,guard,ite_eq_left lens,hs.kn.opds (h.ofText t) hab,
      hs.kn.opds (h.ofText t) hacc,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [show Numerics.Key.sync bf16 bf16 f32 16 width false (env k d t).arch = syncKey width by
      rw [arch]; rfl, syncPath hw, Option.bind_some]
    rfl
  · intro s u v z hs hz good
    obtain ⟨ws,hw,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact ⟨_,install _ hs,cont u v ws hw good⟩

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.mmaSync
