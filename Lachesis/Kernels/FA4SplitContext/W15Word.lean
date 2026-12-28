import Kernels.FA4SplitContext.W15First
import Kernels.AllReduce.Ring.Thread

/-! # The four mailbox words

A visible write no later than the cut of the publishing lane must be
the corresponding component of the one vector store. This also holds
at a cut before the publishing lane has read back the third word. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec Prepare
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j x b n m k s o : Nat} {z : State}
  {l : Location} {e w : H.E} {v : Val} {a' : Access Location Empty .thread}

def value (c : Call) (s : Nat) := if s = 2 then c.batch else 0

def Chosen (S : Launches) (f : Launched) (x : Nat) (t : S.Thread) :=
  t.1.val = 1 ∧ t.2.1.val = x ∧ t.2.2.val/32 = 15 ∧
    Fin.ofNat 32 (f.ℓ.leader x 15 full) = (S.prog.env t).lane

theorem Chosen.unique (ht : Chosen S f x t) (hu : Chosen S f x u) : t = u := by
  have same := congrArg Fin.val (ht.2.2.2.symm.trans hu.2.2.2)
  rw [Tile.lane,Tile.lane] at same
  exact AllReduce.thread_ext (ht.1.trans hu.1.symm) (ht.2.1.trans hu.2.1.symm)
    (by have := ht.2.2.1; have := hu.2.2.1; omega)

theorem shared_fp {q} {op : Op Empty .thread}
    (ev : H.X.ev e = .own t q k (.acc ⟨Tile.shared x o n,op⟩)) :
    H.X.fp e = Tile.shared x o n := by
  rw [fp_own ev]
  simp only [Ev.fp,Tile.shared,List.map_map]
  rfl

theorem shared_bits (H : History c S p f a) (l) (hl : l ∈ Tile.shared x o n) :
    (H.X.space l).bits = 8 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem shared_byte (hl : l ∈ Tile.shared x o n) :
    ∃ i < n, l = (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (o+i)) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  exact ⟨i,List.mem_range.mp hi,rfl⟩

theorem overlap (hl : l ∈ Tile.shared x o n) (hw : l ∈ Tile.shared x i m) :
    o < i+m ∧ i < o+n := by
  obtain ⟨j,hj,rfl⟩ := shared_byte hl
  obtain ⟨b,hb,eq⟩ := shared_byte hw
  simp at eq
  omega

theorem inside (hs : s < 4) (hl : l ∈ Tile.shared x (2384+4*s) 4) :
    l ∈ Tile.shared x 2384 16 := by
  obtain ⟨j,hj,rfl⟩ := shared_byte hl
  refine List.mem_map.mpr ⟨4*s+j,List.mem_range.mpr (by omega),?_⟩
  simp only [Nat.add_assoc]

theorem raw (ev : H.X.ev e = .own t (t,i) k (.acc a')) (hl : l ∈ Tile.shared x o n)
    (hit : H.X.In e l) : l ∈ a'.fp := by
  obtain ⟨j,_,rfl⟩ := shared_byte hl
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) (o+j)) := inferInstance
  exact lone.mem.mp (by rwa [In,fp_own ev] at hit)

theorem mail_event (D : MailOnly H) (hx : x < c.grid) (hl : l ∈ Tile.shared x 2384 16)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) :
    ∃ t : S.Thread, ∃ i k a, Chosen S f x t ∧
      H.X.ev w = .own t (t,i) k (.acc a) ∧ H.X.address w = some 0 ∧
      H.X.proxy w = .generic ∧ (∃ n, a.op = .write .weak n) ∧ l ∈ a.fp := by
  obtain ⟨t,i,k,fp,n,ht,tx,warp,elect,ev,address⟩ := D _ hx _ hl _ wr ni hit
  refine ⟨t,i,k,_,⟨ht,tx,warp,elect⟩,ev,address,proxy_own ev ?_,⟨n,rfl⟩,raw ev hl hit⟩
  intro _ _ eq
  cases eq

theorem within (P : Combine.Path H t (Tile.working c p f t b j) z 295)
    (ht : Chosen S f x t) (ev : H.X.ev w = .own t (t,i) k (.acc a')) (wr : a'.op.writes)
    (hs : s < 4) (hl : l ∈ Tile.shared x (2384+4*s) 4) (hit : l ∈ a'.fp)
    (le : i ≤ P.pre.length) :
    Marks P i (Tile.written (Tile.shared x) c.batch) ∧
    a' = ⟨Tile.shared x (2384+4*s) 4,.write .weak (value c s)⟩ := by
  obtain ⟨_,rfl,_,_⟩ := ht
  obtain ⟨_,_,eq,h⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hst,he⟩ := Option.bind_eq_some_iff.mp h
  have mem : Ev.acc a' ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hst,List.mem_of_getElem? he⟩
  obtain ⟨y,m,g,hy,shape⟩ := Prepare.mark P hr (by rintro rfl; simp at mem) le
  cases slot hy with
  | quiet h =>
    obtain ⟨u,_,rfl⟩ := shared_byte hl
    exact ((h m r shape _ mem wr).2 _ _ hit).elim
  | increment eq =>
    subst y
    obtain ⟨v,rfl⟩ := shape
    simp at mem
    subst a'
    obtain ⟨u,_,rfl⟩ := shared_byte hl
    obtain ⟨a,ha,bad⟩ := List.mem_map.mp hit
    obtain ⟨_,_,rfl⟩ := bytesAt.heap (H.bytes .counter (off:=0) (n:=4) (le_refl 4)) ha
    cases bad
  | full eq | empty eq =>
    subst y
    obtain ⟨_,rfl⟩ := shape
    simp at mem
    subst a'
    have := overlap hl hit
    omega
  | written eq =>
    subst y
    refine ⟨g,?_⟩
    obtain rfl := shape
    simp at mem
    rcases mem with rfl|rfl|rfl|rfl
    all_goals have bounds := overlap hl hit
    · obtain rfl : s = 0 := by omega
      rfl
    · obtain rfl : s = 1 := by omega
      rfl
    · obtain rfl : s = 2 := by omega
      rfl
    obtain rfl : s = 3 := by omega
    rfl

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.within
