import Kernels.DeepSeekRouter.Producer.Actual
import Kernels.DeepSeekRouter.Readback

/-! # Which named words can coincide

Separate the eight private words of a producer thread from the three
shared tables, the host descriptor and the heap. -/

namespace Lachesis.Router.Producer
open Front Exec

variable {g : Gate} {k : KLaunch} {S : Launches} {t u : S.Thread} {o i j n b : Nat}
    {x : Arr} {name : String} {l : Location} {A B : Launched} {H : History g S A B}
    {e : H.E} {d : Trace g k t} {r : Record} {v : Val}

theorem local_mem :
    l ∈ localWord (S := S) t n ↔
      ∃ b < 4, (some t.1.val,Loc.byte (depot S.launches[t.1].d).name
        (some (row t,some (tid t))) (4*n+b)) = l := by
  simp [localWord]

theorem local_fp {q h op} (ev : H.X.ev e = .own t q h (.acc ⟨localWord (S := S) t n,op⟩)) :
    H.X.fp e = localWord (S := S) t n := by
  rw [fp_own ev]
  simp only [Ev.fp,localWord,List.map_map]
  exact List.map_congr_left fun _ _ => rfl

theorem local_bits (H : History g S A B) (hl : l ∈ localWord (S := S) t n) :
    (H.X.space l).bits = 8 := by
  obtain ⟨b,_,rfl⟩ := local_mem.mp hl
  rw [H.own_space t.1 (by intros; simp)]; rfl

theorem local_inj (h : l ∈ localWord (S := S) t i) (h' : l ∈ localWord (S := S) t j) : i = j := by
  obtain ⟨a,b,rfl⟩ := local_mem.mp h
  obtain ⟨c,d,eq⟩ := local_mem.mp h'
  simp only [Prod.mk.injEq,Loc.byte.injEq] at eq
  omega

theorem local_nonempty (t : S.Thread) (i : Nat) : ∃ l, l ∈ localWord (S := S) t i :=
  ⟨_,local_mem.mpr ⟨0,by decide,rfl⟩⟩

theorem local_param {p : Var} (hl : l ∈ localWord (S := S) t i) :
    l ∉ paramBytes (S := S) t.1 p o n := by
  obtain ⟨_,_,rfl⟩ := local_mem.mp hl
  simp [Dispatch.paramBytes]

theorem local_shared (hl : l ∈ localWord (S := S) t i) :
    l ∉ sharedWord (S := S) t j := by
  obtain ⟨_,_,rfl⟩ := local_mem.mp hl
  unfold sharedWord
  split_ifs <;> simp

theorem array_heap (hl : l ∈ arrayBytes (S := S) k t x o n) :
    ∃ a b, l = (some t.1.val,.heap a b) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  unfold arrayLoc
  cases h : k.allocLoc 1 (x.addr k + (o+j)) with
  | none => exact ⟨_,_,rfl⟩
  | some l =>
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap h
    exact ⟨_,_,rfl⟩

theorem local_array (hl : l ∈ localWord (S := S) t i) :
    l ∉ arrayBytes (S := S) k t x o n := by
  obtain ⟨_,_,rfl⟩ := local_mem.mp hl
  intro hit
  obtain ⟨_,_,eq⟩ := array_heap hit
  cases eq

theorem Trace.Actual.restore_only (ha : d.Actual i r) (eq : r = read (localWord (S := S) t n) v) :
    ∃ z : group t = 0, lane t < 8 ∧ i = probeReadAt (d.detail z).groups (Trace.start g k t) ∧
      lane t = n := by
  obtain ⟨l,hl⟩ := local_nonempty (S := S) t n
  cases ha with
  | meet m _ =>
    unfold meetRecord at eq; split at eq <;> cases eq
  | restore h lt =>
    have fp := (Access.mk.inj (Ev.acc.inj (List.cons.inj
      (List.cons.inj (StepOut.mk.inj eq).1).1).1)).1
    exact ⟨h,lt,rfl,local_inj (fp.symm ▸ hl) hl⟩
  | field | bias | logits | groupRead | member | sigmoid =>
    have fp := (Access.mk.inj (Ev.acc.inj (List.cons.inj
      (List.cons.inj (StepOut.mk.inj eq).1).1).1)).1
    have hmem := hl
    rw [← fp] at hmem
    first
      | exact (local_param hl hmem).elim
      | exact (local_shared hl hmem).elim
      | exact (local_array hl hmem).elim
  | pair =>
    have lengths := congrArg List.length (List.cons.inj (StepOut.mk.inj eq).1).1
    cases lengths
  | signal | exit | wait => cases eq
  | _ =>
    have op := (Access.mk.inj (Ev.acc.inj (List.cons.inj
      (List.cons.inj (StepOut.mk.inj eq).1).1).1)).2
    cases op

end Lachesis.Router.Producer
