import Tests.StrongWords
import Proofs.Kit.Walk
import Proofs.Kit.Param

/-!
# A store at an address computed from just its low bit

The store's address takes its low bit from a load (compiled only). The only write that could supply that bit is the
failed store itself, and a line that fails with its operands set makes no access (`Fails`), so the program is safe. Reading
the store as proceeding at a masked address (S:5611–5614) would supply it.
-/

namespace Lachesis.Masked
open Runner Replay

set_option maxHeartbeats 1600000

private def file := (testOf (include_str
  "../../litmus/memory/masked-store-supplies-its-own-low-address-bit.litmus")).toOption.get
  (by native_decide)
private def sample := file.root
def program := sample.prog file.R.d

private abbrev T := RTh sample
private abbrev L := RLoc sample
private abbrev S := TState Front.Reg
private abbrev Rec := StepOut L
private def t0 : T := ⟨0,by native_decide⟩
private def t1 : T := ⟨1,by native_decide⟩
private def e := program.env t0
private def f := program.env t1
private def base (name : String) := ((file.R.V.vars.find? (·.name == name)).map (·.base)).getD 0
private def loc (name : String) (i : Nat) := sample.loc ((locsOf file.R.d 400 (domOf file)).idxOf (.byte name none i))
private def X := loc "x" 0
private def Y := [loc "y" 0,loc "y" 1]
private def ld (a : List L) (v : Val) : Ev L := .acc ⟨a,.read (.strong .relaxed .gpu) .ret v⟩
private def st (a : List L) (n : Nat) : Ev L := .acc ⟨a,.write (.strong .relaxed .gpu) n⟩
private def one (x : Ev L) : Rec := ⟨[[x]],[]⟩
private def skip : Rec := ⟨[],[]⟩

private theorem two (t : T) : t = t0 ∨ t = t1 :=
  (show ∀ t : T, t = t0 ∨ t = t1 by native_decide) t

variable {qs : List Rec} {z : S}

private def start (v : Val) := [one (ld [X] v),skip,skip,skip,skip]

private theorem path (h : Run e e.start qs z) :
    (∃ v, qs <+: start v ++ [one (st Y 1),one .exit]) ∧
    (Prog.NoStep e z → z.pc = 5 ∧ Run e (StrongWords.afterMask e 1) [skip,skip,skip] z ∧
      ∃ v n, qs = start v ∧ Loaded 1 v n ∧ 0 < n) := by
  exact StrongWords.low_bit (src := base "x") (X := X) (pre := [skip,skip,skip])
    (more := [one (st Y 1),one .exit]) (n := 6) (pc := 5) h
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)

private theorem peer (h : Run f f.start qs z) :
    ¬Prog.NoStep f z ∧ ∃ v n, Loaded 2 v n ∧ (n ≠ 0 → qs[0]? = some (one (ld Y v))) ∧
      qs <+: [one (ld Y v),one (st [X] (n % 256)),one .exit] :=
  StrongWords.forward (X := X) (Y := Y) (src := base "y") (dst := base "x") (k := 2) h (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

private def access : Instr Front.Reg := .st (.strong .relaxed .gpu) (.sp .global) 2 (.disp 3 64 0) [.imm 1]

private def middle : List Taken := [1,base "y",base "y" + 1].map fun n => (.all,.all n)

/-- No effect other than exit can follow this failed line. -/
private theorem issue (hp : z.pc = 5) (hr : Run e (StrongWords.afterMask e 1) [skip,skip,skip] z)
    (hz : Prog.NoStep e z) (h : Prog.Later e z qs) : ∀ r ∈ qs, r.unit = [] ∧ ∀ a ∈ r.own.flatten, a.fp = [] := by
  have set := StrongWords.reached (n := 6) (pc := 5) middle (p := fun z => access.srcs.all fun a => (z.val e a).isSome)
    (by native_decide) hr (by native_decide)
  have ht := later_exit hz h (g := none) (i := access) (by rw [hp]; native_decide) (List.all_eq_true.mp set) rfl
    (by simp only [TState.adv,hp]; native_decide)
  intro r hr
  rcases (by simpa using ht.subset hr) with rfl|rfl <;> simp [Ev.fp]

/-- A failing thread has no store to y. Thus the peer can only copy an initial
zero to x, contradicting the nonzero bit in the failing load. -/
theorem no_failure : ¬program.Undefined := by
  refine StrongWords.no_echo (X := X) (Y := Y) two (by native_decide) ?_ (fun _ _ h => peer h)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  intro xs s h hz
  obtain ⟨hp,hs,v,n,rfl,load,big⟩ := (path h).2 hz
  refine ⟨⟨v,n,rfl,load,big,?_⟩,fun _ hl => issue hp hs hz hl⟩
  intro r hr
  simp only [start,List.mem_cons,List.not_mem_nil,or_false,or_self] at hr
  exact hr

open StrongWords

theorem safe : program.Safe := by
  refine StrongWords.safe [[X],Y] 7 (by native_decide) (by native_decide) ?_ no_failure
  intro t qs z h
  rcases two t with rfl|rfl
  · obtain ⟨v,hp⟩ := (path h).1
    refine ⟨hp.length_le,?_⟩
    intro r hr
    have hm := hp.subset hr
    simp only [start,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [one,skip,Good]
    · exact .load (by simp) _
    · exact .store (by simp) _
    · exact .exit
  · obtain ⟨_,v,n,_,_,hp⟩ := peer h
    refine ⟨hp.length_le.trans (by decide : 3 ≤ 7),?_⟩
    intro r hr
    have hm := hp.subset hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl <;> simp [one,Good]
    · exact .load (by simp) _
    · exact .store (by simp) _
    · exact .exit

#print axioms safe

end Lachesis.Masked
