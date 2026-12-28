import Kernels.FA4SplitContext.FMmaSpan
import Kernels.FA4SplitContext.FPlain

/-! # Matrix instructions cannot act as mailbox reads or writes -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}

theorem noWord {fp : List Location} (h : ∀ l ∈ fp, Away l) : ¬CoversWord fp := by
  rintro ⟨x,b,hit⟩
  have yes := (hit _).mpr (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)
  exact h _ yes x (W15.offset b + 0) (by cases b <;> decide) (by cases b <;> decide) rfl

private theorem cellsAway {x : Mma} {k h} {ds : List Location}
    (hd : (S.prog.env t).mmaCells x some k h = some ds) : ∀ l ∈ ds, Away l := by
  intro l hl
  unfold Env.mmaCells at hd
  obtain ⟨_,_,he⟩ := mapM_mem hd _ hl
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,loc,rfl⟩ := he
  exact tensor_away loc

private theorem dims {x : Mma} (hk : x.kind = .f16) (ho : x.ok 1) : 4 < x.m ∧ 4 < x.n := by
  simp only [Mma.ok,hk,show (MmaKind.f16 == .wsF16) = false from rfl,
    Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at ho
  obtain ⟨⟨⟨_,⟨⟨⟨⟨⟨⟨⟨_,m⟩,_⟩,_⟩,n⟩,_⟩,_⟩,_⟩⟩,_⟩,_⟩ := ho
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at m
  constructor
  · rcases m with ⟨h,_⟩|h <;> omega
  · exact Nat.lt_of_lt_of_le (by decide) (show 8 ≤ x.n from of_decide_eq_true n)

set_option maxHeartbeats 1900000 in
private theorem wide (H : History c S p f a) (ht : t.1.val = 1)
    {x : Mma} {h : Nat} {rs : List (List Location × AsyncOperand)}
    (hk : x.kind = .f16) (ho : x.ok 1)
    (hm : (S.prog.env t).mmaReads x [.own] h = some rs) :
    ∀ p ∈ rs, ¬CoversWord p.1 := by
  obtain ⟨ma,nb⟩ := dims hk ho
  unfold Env.mmaReads at hm
  simp only [Option.bind_eq_bind,hk,List.length_singleton,Nat.div_one] at hm
  obtain ⟨d,hd,hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain rfl : d = .own := by simpa using List.mem_of_getElem? hd
  have tm : ∀ {ts : List Nat} {fp : List Location},
      ((ts.mapM ((S.prog.env t).locate (.sp .tmem) 1)).bind fun a => a.mapM some) = some fp →
      ¬CoversWord fp := by
    intro ts fp h
    apply noWord
    intro l hl
    obtain ⟨cs,hcs,hm⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj ((mapM_some_self _).symm.trans hm)
    obtain ⟨_,_,loc⟩ := mapM_mem hcs _ hl
    exact tensor_away loc
  intro b hb
  split at hm
  all_goals
    obtain ⟨as,has,hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨bs,hbs,hm⟩ := Option.bind_eq_some_iff.mp hm
    split at hm
  all_goals
    obtain ⟨cs,hcs,hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨fs,hfs,hm⟩ : ∃ fs, (∀ q ∈ fs, ¬CoversWord q.1) ∧ some (as :: bs ++ cs ++ fs) = some rs := by
      split at hm
      · exact ⟨[],by simp,by simpa using hm⟩
      obtain ⟨fa,hfa,hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨fb,hfb,hm⟩ := Option.bind_eq_some_iff.mp hm
      refine ⟨_,?_,by simpa only [Option.pure_def,Option.bind_some] using hm⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      rintro q (rfl|rfl)
      exacts [tm hfa,tm hfb]
    cases hm
    rcases List.mem_append.mp hb with hb|hb
    swap
    · exact hfs b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · obtain ⟨_,hfp,rfl⟩ := Option.map_eq_some_iff.mp has
      first | exact tm hfp | exact mmaWide H ht (d:=x.a) (tr:=x.transA) (code:=x.atype) ma hfp
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨d,hd,hb⟩ := mapM_mem hbs _ hb
      obtain rfl : d = .own := by simpa using hd
      obtain ⟨_,hfp,rfl⟩ := Option.map_eq_some_iff.mp hb
      exact mmaWide H ht (d:=x.b) (tr:=x.transB) (code:=x.btype) nb hfp
    first
      | (obtain ⟨ds,hds,rfl⟩ := Option.map_eq_some_iff.mp hcs
         split at hb
         · simp at hb
         obtain rfl := List.mem_singleton.mp hb
         exact noWord (cellsAway hds))
      | (simp only [Option.pure_def, Option.some.injEq] at hcs; subst cs; simp at hb)

/-- The unit writes only to Tensor Memory. None of its inputs can be one
mailbox word, even when a descriptor operand is unconstrained. -/
structure Apart (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, Away l
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, (b.op.writes → ∀ l ∈ b.fp, Away l) ∧ ¬CoversWord b.fp

set_option maxHeartbeats 1100000 in
theorem mma_apart (H : History c S p f a) (ht : t.1.val = 1)
    {rd ra rb ri en : Src Reg} {o : Nat} {aT : Option Nat} {ms : List (Src Reg)}
    (hs : Instr.step (S.prog.env t) s u v (.mma .f16 rd o ra aT rb ri ms none en) =
      some (r,z)) : Apart r := by
  have sides : (S.prog.env t).sides = some [.own] := by
    unfold Env.sides
    rw [(plain H ht).1]
  simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨x,hx,ss,rfl,_,ho,_,_,us,hu,rfl,_⟩ := hs
  have hk : x.kind = .f16 := by
    simp only [Env.mmaOf,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := hx
    rfl
  refine ⟨?_,?_⟩
  · intro st hst b hb
    obtain rfl := List.mem_singleton.mp hst
    simp at hb
  intro bs hb e he
  obtain ⟨_,_,eq⟩ := mapM_mem hu bs hb
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨_,hr,d,which,_,hd,rfl⟩ := eq
  rcases List.mem_append.mp he with he|he
  · obtain ⟨⟨⟨l,o⟩,_⟩,hz,rfl⟩ := List.mem_map.mp he
    exact ⟨(fun hw => by cases hw),wide H ht hk ho hr (l,o) (List.fst_mem_of_mem_zipIdx hz)⟩
  split at he
  · contradiction
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? which)
  exact ⟨fun _ => cellsAway hd,noWord (cellsAway hd)⟩

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.mma_apart
