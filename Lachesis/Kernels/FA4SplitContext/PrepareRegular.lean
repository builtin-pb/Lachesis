import Kernels.FA4SplitContext.PrepareInitialized

/-! # Defined operations in the scheduler

Only the rendezvous and CTA barrier access object state. An
ordinary read gets a number. The shared atomic starts at zero.
Consequently no access updates an mbarrier or leaves an allocator
obligation, and only global and shared data can receive blind stores.
-/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E}
  {i k j o n : Nat} {y : Ev Location} {l : Location} {fp : List Location}

structure Proper (H : History c S p f a) (e : H.E) : Prop where
  defined : ∀ op ∈ H.X.acc? e, op.2.defined = true
  phase : ¬H.X.mbUpdate e
  free : H.X.Writes e → (H.X.wv e).owed = false
  area : ∀ l, H.X.In e l → H.X.space l = .global ∨ H.X.space l = .param ∨
      l ∈ scratch ∨ H.X.space l = .res
  writes : H.X.Writes e → ∀ l, H.X.In e l →
      ((∃ n, H.X.wv e = .num n) ∧ (H.X.space l = .global ∨ l ∈ scratch)) ∨
      (H.X.Reads e ∧ H.X.space l = .res)

namespace Proper
variable {v : Val}

theorem read (ev : H.X.ev w = .own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩))
    (num : ∃ n, v = .num n)
    (where_ : ∀ l, H.X.In w l → H.X.space l = .global ∨ H.X.space l = .param ∨ l ∈ scratch) :
    Proper H w := by
  obtain ⟨n,rfl⟩ := num
  have no : ¬H.X.Writes w := by simp [Writes,acc?,ev,Op.writes]
  refine ⟨?_,by simp [mbUpdate,upd?,acc?,ev],fun h => (no h).elim,?_,fun h => (no h).elim⟩
  · intro op mem
    simp only [Option.mem_def,acc?,ev,Option.some.injEq] at mem
    subst op
    rfl
  · intro l hl
    exact (where_ l hl).imp_right (Or.imp_right Or.inl)

theorem data (ev : H.X.ev w = .own t (t,i) k (.acc ⟨fp,.write .weak n⟩))
    (where_ : ∀ l, H.X.In w l → H.X.space l = .global ∨ l ∈ scratch) : Proper H w := by
  have val : H.X.wv w = .num n := by rw [wv,acc?,ev]; rfl
  refine ⟨?_,by simp [mbUpdate,upd?,acc?,ev],fun _ => by rw [val]; rfl,?_,
    fun _ l hl => .inl ⟨⟨_,val⟩,where_ l hl⟩⟩
  · intro op mem
    simp only [Option.mem_def,acc?,ev,Option.some.injEq] at mem
    subst op; rfl
  intro l hl
  exact (where_ l hl).imp_right (fun h => .inr (.inl h))

theorem inc (F : Frame H) (ht : t.1.val = 0)
    (ev : H.X.ev w = .own t (t,i) k (.acc ⟨scratch,increment c.work v⟩)) : Proper H w := by
  obtain ⟨_,⟨P⟩⟩ := openPath H ht
  obtain rfl := (located F ht P ev).1
  have word : ∀ l, H.X.In w l → l ∈ scratch := fun _ h => by rwa [In,scratch_fp ev] at h
  have num := increment_value F ht ev
  refine ⟨?_,by simp [mbUpdate,upd?,acc?,ev,increment],fun _ => by rw [num]; rfl,
    fun l h => .inr (.inr (.inl (word l h))),fun _ l h => .inl ⟨⟨_,num⟩,.inr (word l h)⟩⟩
  intro op mem
  simp only [Option.mem_def,acc?,ev,Option.some.injEq] at mem
  subst op
  rw [reset_value F ht ev]
  rfl

end Proper

theorem counted_proper (H : History c S p f a) {w : H.E} {l : Location}
    [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l]
    (word : H.X.Counted l) (space : H.X.space l = .res)
    (hit : H.X.In w l) (ni : ¬H.X.IsInit w) : Proper H w := by
  have area (k) (h : H.X.In w k) : H.X.space k = .res := by
    cases word.one hit h
    exact space
  refine ⟨fun _ => word.defined H.graph H.ok hit,?_,
    fun wr => word.owed H.graph H.ok wr hit,fun _ h => .inr (.inr (.inr (area _ h))),
    fun wr _ h => .inr ⟨(word.reads (.inr wr) ni hit).1,area _ h⟩⟩
  rcases word.acc w hit ni with ⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩ <;>
    simp [mbUpdate,upd?,acc?,ev]

theorem barrier_proper (H : History c S p f a) {w : H.E} {κ : Fin S.launches.length}
    (G : H.Barriers κ) (ht : t.1.val = κ.val)
    (hit : H.X.In w ((S.prog.env t).bar 0)) (ni : ¬H.X.IsInit w) : Proper H w := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone ((S.prog.env t).bar 0) :=
    by rw [History.bar]; infer_instance
  have word := H.barWord t G ht
  obtain ⟨_,_,_,_,kind⟩ := H.bar_events t G ht hit ni
  have rd : H.X.Reads w := by
    rcases kind with ⟨_,ev⟩|⟨_,_,ev⟩ <;> rw [Reads,acc?,ev] <;> rfl
  have fp : H.X.fp w = [(S.prog.env t).bar 0] := by
    rcases kind with ⟨_,ev⟩|⟨_,_,ev⟩ <;> rw [fp_own ev,History.bar] <;> rfl
  have area (k) (h : H.X.In w k) : H.X.space k = .res := by
    rw [In,fp,List.mem_singleton] at h
    rw [h,History.bar]
    simp only [H.graph.space,Launches.prog,Option.bind_some,List.getElem?_eq_getElem t.1.isLt]
    rfl
  refine ⟨?_,?_,?_,fun _ h => .inr (.inr (.inr (area _ h))),fun _ _ h => .inr ⟨rd,area _ h⟩⟩
  · intro op mem
    obtain ⟨s,val,ok⟩ := word.rv_bar H.ok rd hit
    rcases kind with ⟨v,ev⟩|⟨p,v,ev⟩
    · simp [acc?,ev,rv] at mem val
      subst op
      simp [Op.defined,val,Upd.eval,BarState.arrive,ok]
    · simp [acc?,ev,rv] at mem val
      subst op
      simp [Op.defined,val,Cond.eval]
  · rcases kind with ⟨_,ev⟩|⟨_,_,ev⟩ <;> simp [mbUpdate,upd?,acc?,ev]
  · intro wr
    obtain ⟨s,val,_⟩ := word.wv_bar H.ok wr hit
    rw [val]; rfl

end Lachesis.FA4SplitContext.Prepare
