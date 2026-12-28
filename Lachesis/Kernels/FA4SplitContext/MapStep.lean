import Kernels.FA4SplitContext.MapEdits
import Kernels.FA4SplitContext.PreparePlan

/-! # Walking one tensormap.replace and retaining its exact effect -/

namespace Lachesis.FA4SplitContext.Tile
open Flow Front Prepare

variable {L : Type} {e : Env Reg L} {c : Call} {p f a : Launched}

/-- Values are left unconstrained on an undecodable source. The source
is determined later from the seed stores and earlier edits. -/
def edit (pc : Nat) (ls : List L) (c : Call) (k : KLaunch) (b : Nat)
    (field : MapField) : Entry L where
  pc := pc
  shape _ out := ∃ v y,
    out = ⟨[[.acc ⟨ls,.rmw .weak (.atom .exch [y] 128) none v⟩]],[]⟩ ∧ y < 2^1024 ∧
    ∀ x n, v = .num x → x < 2^1024 → k.mapOf x = some (c.view .v n) →
      k.mapOf y = some (c.view .v (if field = .dim 1 then c.k (b+1) else n))

theorem replace (H : Host c p f a) (text : OfText e forward.line 5309 0)
    {pc n m b addr val : Nat} {rs : Regs} {dst src : Src Reg} {field : MapField}
    {ls : List L} {tail : List (Entry L)}
    (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (none,.tmapReplace (.sp .global) dst field src))
    (hd : opd 0 rs dst = some addr) (hv : opd 0 rs src = some val)
    (mem : e.bytes (.sp .global) 128 128 addr = some ls) (len : ls.length = 128)
    (maps : e.mapOf = f.ℓ.mapOf) (hb : b < c.batch) (op : (field,val) ∈ edits c b)
    (next : Walk e n (pc+1) m rs tail) :
    Walk e (n+1) pc m rs (edit pc ls c f.ℓ b field :: tail) := by
  classical
  refine act text hp line (fun s hs => ?_) ?_
  · refine ⟨{Told.all with own := fun _ => .leftover},
        {Pick.all with num := fun _ => 0},⟨[[.acc ⟨ls,
          .rmw .weak (.atom .exch [0] 128) none .leftover⟩]],[]⟩,s.adv,?_⟩
    simp [Instr.step,hs.kn.opd text hd,hs.kn.opd text hv,mem,guard]
  rintro s out z hs ⟨u,d,h⟩
  simp only [Instr.step,hs.kn.opd text hd,hs.kn.opd text hv,mem,len,Option.bind_eq_bind,
    Option.bind_some,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,exists_const] at h
  obtain ⟨⟨fit, effect⟩,rfl,rfl⟩ := h
  refine ⟨⟨_,_,rfl,fit,?_⟩,fun _ => ⟨_,_,hs.next,next⟩⟩
  intro x l vx lt read
  apply H.edit_bits hb op lt read
  rw [vx] at effect
  simp only [Env.Reads,maps] at effect
  exact effect

#print axioms replace
end Lachesis.FA4SplitContext.Tile
