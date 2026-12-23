import Proofs.Snapshot.Fp8Gemm.Defined.Plain
import Proofs.Kit.Barriers.Continue.Basic

/-! # A synchronizing call has a step

Where its address names a word of shared memory in reach and its operands are numbers. The words are those of any kernel; the
first GEMM's `Defined/Sites.lean` holds the same lemmas beside that kernel's sites. -/
namespace Lachesis.Static
open Flow Barriers Project.Defined

variable {L : Type} {e : Env Nat L} {s : State} {a n tx q : Src Nat} {x y : Nat}

theorem waits {o sc d hint} (ha : s.val e a = some x) (room : (e.mbar (.sp .shared) x).isSome) (hq : (s.val e q).isSome)
    (hh : (hint.mapM (s.val e)).isSome) : Can e s (.waitLoop o sc d a .parity q [] d false hint) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp hh
  refine Barriers.Operands.existsStep (c := (.num 0,.num 0)) ?_
  have out (n : Nat) : Guard.eval e (s.set d n) (some (d,false)) = some (n == 0) := by
    cases n <;> simp [Guard.eval,TState.val,TState.set]
  simp [Instr.step,ha,hl,hp,hm,iter,runBody,Exits,out,guard]

theorem posts {o sp d} (ha : s.val e a = some x) (room : (e.mbar sp x).isSome) (hn : s.val e n = some y)
    (count : (mbCount (y % 2^32)).isSome) (ht : (s.val e tx).isSome) : Can e s (.arrive o sp d a n tx) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp count
  refine Barriers.Operands.existsStep (c := (.num 0,0)) ?_
  simp only [Instr.step,ha,hl,hn,hp,hm,Option.bind_eq_bind,Option.bind_some]; rfl

theorem starts (ha : s.val e a = some x) (room : (e.mbar (.sp .shared) x).isSome) (hn : s.val e n = some y)
    (count : (mbCount (y % 2^32)).isSome) : Can e s (.mbInit a n) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp count
  refine Barriers.Operands.existsStep (c := ()) ?_
  simp only [Instr.step,ha,hl,hn,hm,Option.bind_eq_bind,Option.bind_some]; rfl

theorem puts {o sp k} {xs : List (Src Nat)} (ha : s.val e a = some x) (room : (e.elems sp k xs.length x).isSome)
    (vals : (xs.mapM (s.val e)).isSome) : Can e s (.st o sp k a xs) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp vals
  refine Barriers.Operands.existsStep (c := ()) ?_
  simp [Instr.step,ha,hl,hm]

theorem maps {d} (ha : s.val e a = some x) (hn : s.val e n = some y) (room : (e.mapa x y).isSome) : Can e s (.mapa d a n) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  exact ⟨(),_,_,by simp only [Instr.step,ha,hn,hl,Option.bind_eq_bind,Option.bind_some]; rfl⟩

theorem commits {cm : Src Nat} {m : Nat} (ha : s.val e a = some x) (hm : s.val e cm = some m)
    (room : ∀ z ∈ e.dests .cluster (some m), ((z.2 x).bind (e.mbar z.1)).isSome) : Can e s (.commit a (some cm)) := by
  let zs : List Val := (e.dests .cluster (some m)).map fun _ => .num 0
  refine Barriers.Operands.existsStep (c := zs) ?_
  have size : zs.length = (e.dests .cluster (some m)).length := List.length_map _
  have mask : (some cm).mapM (s.val e) = some (some m) := by simp [hm]
  simp only [Instr.step,ha,mask,Option.bind_eq_bind,Option.bind_some,guard,size,ite_true,Option.pure_def]
  refine Option.isSome_iff_exists.mpr ?_
  obtain ⟨us,hu⟩ := Option.isSome_iff_exists.mp (Front.mapM_isSome (l := (e.dests .cluster (some m)).zip zs)
    (f := fun x_1 => (x_1.1.2 x).bind fun b => (e.mbar x_1.1.1 b).bind fun l =>
      some [(Access.signal l (Upd.mb 1 0) x_1.2 : Access L Nat .unit)]) fun z hz => by
      obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (room z.1 (List.of_mem_zip hz).1)
      obtain ⟨v,hv,hl⟩ := Option.bind_eq_some_iff.mp hl
      simp [hv,hl])
  exact ⟨_,by rw [hu]; rfl⟩

end Lachesis.Static
