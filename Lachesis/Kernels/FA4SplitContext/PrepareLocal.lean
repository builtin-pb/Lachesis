import Kernels.FA4SplitContext.PrepareWitness

/-! # All accesses to the scalar shared word

Each occupies the unique position of a singleton record, so a tag
identifies an event, including in an incomplete admitted graph. -/

namespace Lachesis.FA4SplitContext
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j m n pc k : Nat}
  {r : StepOut (Option Nat × Loc)} {v : Val} {l : Option Nat × Loc}

namespace History

theorem singleton (H : History c S p f a)
    {d e : H.E} {x y z : Ev (Option Nat × Loc)} {j}
    (hr : (H.runs t)[i]? = some ⟨[[x]],[]⟩)
    (hd : H.X.ev d = .own t (t,i) k y) (he : H.X.ev e = .own t (t,i) j z) : d = e := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {w h s} (ev : H.X.ev w = .own t (t,i) h s) : name w = .own t i 0 0 := by
    obtain ⟨q,b,eq,tag,ho⟩ := Prog.own_name hn ev
    obtain rfl : i = q := (Prod.mk.inj eq).2
    cases h <;> cases b <;> simp [ownAt,hr] at ho
    exact tag
  exact inj ((one hd).trans (one he).symm)

end History
namespace Prepare

variable {z : TState Reg} {e d : H.E} {op : Op Empty .thread}

theorem scratch_fp {q} (ev : H.X.ev e = .own t q k (.acc ⟨scratch,op⟩)) :
    H.X.fp e = scratch := by
  rw [fp_own ev]
  rfl

theorem disjoint_word (x : Buffer) (b : Nat)
    (hl : l ∈ scratch) : l ∉ cells c p b x := by
  intro he
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨_,hx,eq⟩ := List.mem_map.mp he
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  unfold arrayLoc at eq
  cases h : p.ℓ.allocLoc 1 (c.base x + ((if x = .counter then 0 else 4*b)+j)) with
  | none => rw [h] at eq; cases eq
  | some a =>
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap h
    rw [h] at eq; cases eq

theorem writes_word (F : Frame H) (hl : l ∈ scratch) (wr : H.X.Writes e)
    (ne : ¬H.X.IsInit e) (hit : H.X.In e l) :
    ∃ t : S.Thread, t.1.val = 0 ∧ ∃ i k op,
      H.X.ev e = .own t (t,i) k (.acc ⟨scratch,op⟩) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have held : (some 0,Loc.byte "__dynamic_shmem__0" (some (0,none)) j) ∈ scratch :=
    List.mem_map.mpr ⟨j,hj,rfl⟩
  cases ev : H.X.ev e with
  | init => exact (ne ⟨_,_,ev⟩).elim
  | unit a b =>
    obtain ⟨u,i,r,eq,hr,hu⟩ := H.unit_owner ev hit
    exact (hu (record H (Option.some.inj eq).symm hr).1).elim
  | own t q k x =>
    have ht := (Option.some.inj (H.owner ev hit)).symm
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    cases x with
    | acc a =>
      obtain ⟨fp,op⟩ := a
      have dst : Destination (S.prog.env t) c p (tid t) fp := destination F ht ev wr
      have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
          (some 0,.byte "__dynamic_shmem__0" (some (0,none)) j) := inferInstance
      rw [In,fp_own ev] at hit
      have raw : (some 0,Loc.byte "__dynamic_shmem__0" (some (0,none)) j) ∈ fp := lone.mem.mp hit
      cases dst with
      | localWord => exact ⟨_,ht,i,k,op,rfl⟩
      | meet => simp [History.meet] at raw
      | bar => simp [History.bar] at raw
      | counter => exact (disjoint_word _ _ held raw).elim
      | output => exact (disjoint_word _ _ held raw).elim
    | _ => simp [Writes,acc?,ev] at wr

theorem located (F : Frame H) (ht : t.1.val = 0) (P : OpenPath H t z)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨scratch,op⟩)) :
    k = 0 ∧ (H.runs t)[i]? = some ⟨[[.acc ⟨scratch,op⟩]],[]⟩ ∧
    ((tid t = 0 ∧ Marks P i (write 22 scratch 0) ∧ op = .write .weak 0) ∨
     (tid t = 0 ∧ Marks P i (anyTotal scratch) ∧ ∃ w y, op = increment w y) ∨
     (Marks P i (unknown 89 scratch) ∧ ∃ y, op = .read .weak .ret y)) := by
  obtain ⟨_,j,eq,hit⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨s,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  have get {o : Op Empty .thread} (h : r = ⟨[[.acc ⟨scratch,o⟩]],[]⟩) :
      k = 0 ∧ op = o := by
    subst r
    cases k <;> simp at hs
    subst s
    cases j <;> simp at hj
    exact ⟨rfl,hj.symm⟩
  obtain ⟨x,m,mark,hx,shape⟩ := open_mark F ht P ev hr
  have touched : Ev.acc ⟨scratch,op⟩ ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨s,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  rcases (slot hx).on_word shape touched with ⟨lead,rfl|rfl⟩|rfl
  · obtain ⟨rfl,rfl⟩ := get shape
    exact ⟨rfl,hr.trans (congrArg some shape),.inl ⟨lead,mark,rfl⟩⟩
  · obtain ⟨w,v,eq⟩ := shape
    obtain ⟨rfl,rfl⟩ := get eq
    exact ⟨rfl,hr.trans (congrArg some eq),.inr (.inl ⟨lead,mark,w,v,rfl⟩)⟩
  · obtain ⟨v,eq⟩ := shape
    obtain ⟨rfl,rfl⟩ := get eq
    exact ⟨rfl,hr.trans (congrArg some eq),.inr (.inr ⟨mark,v,rfl⟩)⟩

end Prepare
end Lachesis.FA4SplitContext
