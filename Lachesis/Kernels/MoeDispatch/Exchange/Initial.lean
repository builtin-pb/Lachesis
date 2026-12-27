import Kernels.MoeDispatch.Exchange.Tag
import Kernels.AllReduce.Ring.Initial

/-! # A flag on first use

Every initial byte comes from the host. The restart may have happened
at a wrap of the phase counter. -/

namespace Lachesis.Dispatch.Exchange
open Front Exec
open AllReduce (globalBytes)

private theorem lookup {xs : List (Nat × Nat)} {a v : Nat}
    (mem : (a,v) ∈ xs) (only : ∀ w, (a,w) ∈ xs → w = v) : xs.lookup a = some v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨b,w⟩ := x
    by_cases eq : a = b
    · subst b
      rw [List.lookup_cons, only w (by simp)]
      simp
    · have ne : (a,v) ≠ (b,w) := by simp [eq]
      rw [List.lookup_cons]
      rw [beq_eq_false_iff_ne.mpr eq]
      exact ih ((List.mem_cons.mp mem).resolve_left ne) (fun w h => only w (.tail _ h))

def initially (n i : Nat) := if i%2 = 0 then (2*n-1) % 2^32 else 2*n % 2^32

theorem initial_ne {n i : Nat} (first : i < 2) : initially n i ≠ tag n i := by
  unfold initially tag
  split <;> omega

private theorem high (c s : Nat) : 1024 ≤ At.combine c s := by
  unfold At.combine
  omega

theorem at_flag {c n i s : Nat} (hs : s < 8) :
    (ready c n).lookup (offset c i s) = some (initially n i) := by
  apply lookup
  · apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨s,List.mem_range.mpr hs,?_⟩
    unfold offset initially
    split <;> simp
  · intro w h
    simp only [ready,List.mem_cons,List.mem_flatMap,List.mem_range,List.not_mem_nil,or_false,
      Prod.mk.injEq] at h
    have hi := high c s
    rcases h with ⟨a,-⟩ | ⟨r,hr,h⟩
    · unfold offset At.dispatch at a
      split at a <;> omega
    · have hr' := high c r
      unfold initially
      unfold offset At.dispatch At.received at h
      split_ifs at h ⊢ <;> omega

theorem init_byte {a : Calls} {r b i s : Nat} (hr : r < 8) (hs : s < 8) (hb : b < 4) :
    (a.init r (offset a.capacity i s + b)).map Fin.val =
      some (initially a.before i / 256^b % 256) := by
  have align : offset a.capacity i s % 4 = 0 := by
    unfold offset At.dispatch At.combine
    unfold At.array At.payload At.align
    rw [Nat.mul_assoc 8]
    split <;> omega
  have base : (offset a.capacity i s + b)/4*4 = offset a.capacity i s := by omega
  have rem : (offset a.capacity i s + b)%4 = b := by omega
  rw [Calls.init, ite_eq_left hr, base, at_flag hs, rem]
  simp [Fin.ofNat, bits, pow_mul]

theorem read_first {S : Launches} {a : Calls} (init : S.init = a.init)
    {runs} {E : Type} {X : Exec _ E} (graph : S.prog.ExecutesUpTo runs X)
    (ok : X.Admitted) {r s i : Nat} (hr : r < 8) (hs : s < 8)
    {e : E} (rd : X.Reads e) (fp : X.fp e = globalBytes r (offset a.capacity i s) 4)
    (src : ∀ w l, X.rf w l e → X.IsInit w) :
    X.rv e = .num (initially a.before i) := by
  refine AllReduce.globalBytes.read_init graph ok rd fp ?_ ?_ ?_
  · intro b hb
    rw [init]
    exact init_byte hr hs hb
  · unfold initially
    split <;> apply Nat.mod_lt <;> decide
  · intro l hl
    obtain ⟨w,rf⟩ := ok.wf.rf_total e l rd (by rwa [In,fp])
    exact ⟨w,src _ _ rf,rf⟩

end Lachesis.Dispatch.Exchange
