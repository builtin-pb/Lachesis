import Kernels.FA4SplitContext.PrepareSum

/-! # The scheduler's three global stores

The coarse address result already confines these stores. With the
shared publication justified, the exact script now determines their
values and unique positions as well. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j m n pc k b v : Nat}
  {z : State} {fp : List (Option Nat × Loc)} {x : Entry (Option Nat × Loc)}
  {env : Env Reg (Option Nat × Loc)}

theorem reaches_exact (F : Frame H) (ht : t.1.val = 0) (P : Path H t z)
    {e : H.E} {y} (ev : H.X.ev e = .own t (t,i) k y) : i ≤ P.pre.length := by
  by_contra! lt
  have late := past F P ht (inputs F) lt ev
  have count := (plan H ht).count
  rw [P.script_eq,meetings,List.map_append,List.sum_append] at count
  unfold meetings at late
  omega

inductive Site (c : FA4SplitContext.Call) (p : Launched) (b : Nat) :
    Entry (Option Nat × Loc) → Prop where
  | reset (lead : b=0) : Site c p b (write 26 (cells c p b .counter) 0)
  | blocks (live : b<c.batch) : Site c p b (write 113 (cells c p b .blocks) (c.m b))
  | counts (live : b<c.batch) : Site c p b (write 115 (cells c p b .counts) (c.count b))

def Allowed (c : FA4SplitContext.Call) (p : Launched) (b : Nat) (x : Entry (Option Nat × Loc)) : Prop :=
  ∀ m r, x.shape m r → ∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes →
    a.fp.length = 4 → a.fp ≠ scratch → Site c p b x

private theorem Allowed.read : Allowed c p b (Prepare.read pc fp v) := by
  rintro _ _ ⟨_,rfl⟩ a h wr
  simp at h; subst a; contradiction

private theorem Allowed.twins {x y l r} : Allowed c p b (Prepare.twins pc l r x y) := by
  rintro _ _ ⟨_,_,rfl⟩ a h wr
  simp at h; rcases h with rfl|rfl <;> contradiction

private theorem Allowed.launch : Allowed c p b handed := by
  rintro _ _ ⟨_,rfl⟩ a h; simp at h

private theorem Allowed.exit : Allowed c p b last := by
  rintro _ _ rfl a h; simp at h

private theorem Allowed.shfl {values} : Allowed c p b (exchange env pc values) := by
  rintro _ _ ⟨_,_,_,_,h⟩ a hit _ len
  rcases h with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv] at hit <;>
    rcases hit with rfl|rfl <;> simp at len

private theorem Allowed.bar : Allowed c p b (barrier env pc) := by
  rintro _ _ ⟨_,_,_,_,h⟩ a hit _ len
  rcases h with rfl | ⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,barEvs] at hit <;>
    rcases hit with rfl|rfl|rfl|rfl <;> simp at len

private theorem Allowed.total : Allowed c p b (Prepare.total scratch v) := by
  rintro _ _ ⟨_,rfl⟩ a h _ _ ne
  simp at h; subst a; exact (ne rfl).elim

private theorem Allowed.shared : Allowed c p b (write 22 scratch 0) := by
  rintro _ _ rfl a h _ _ ne
  simp at h; subst a; exact (ne rfl).elim

private theorem Allowed.fetch {len} (h : x ∈ Prepare.fetch c b pc fp len) : Allowed c p b x := by
  unfold Prepare.fetch at h
  split at h <;> simp at h
  subst x; exact .read

set_option maxHeartbeats 900000 in
theorem allowed (hx : x ∈ trace t c p) : Allowed c p (tid t) x := by
  rcases List.mem_append.mp hx with par | hx
  · simp only [params,List.mem_cons,List.not_mem_nil,or_false] at par
    rcases par with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact .read | exact .twins
  simp only [afterParams,throughIndex,fromQ,fromK,results,rounds,ending,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h |
    (h|h|h|h|h) | h | h | h | h <;>
    try (subst x; first | exact .launch | exact .shfl | exact .bar | exact .read)
  · unfold zeros at h
    split at h <;> simp at h
    subst x; exact .shared
  · unfold zeros at h
    split at h <;> simp at h
    next lead => subst x; exact fun _ _ _ _ _ _ _ _ => .reset lead
  · exact .fetch h
  · exact .fetch h
  · unfold increments at h
    split at h <;> simp at h
    subst x; exact .total
  · unfold publication at h
    split at h <;> simp at h
    next live =>
      rcases h with rfl|rfl|rfl
      · exact fun _ _ _ _ _ _ _ _ => .blocks live
      · exact fun _ _ _ _ _ _ _ _ => .counts live
      · exact .exit
    next => subst x; exact .exit

def target : Buffer → Nat
  | .counter => 26 | .blocks => 113 | _ => 115

def payload (c : FA4SplitContext.Call) (b : Nat) : Buffer → Nat
  | .counter => 0 | .blocks => c.m b | _ => c.count b

theorem Site.describe (site : Site c p b x) :
    ∃ y : Buffer, (y = .counter ∧ b = 0 ∨ (y=.blocks ∨ y=.counts) ∧ b < c.batch) ∧
      x = write (target y) (cells c p b y) (payload c b y) := by
  cases site with
  | reset lead => exact ⟨.counter,.inl ⟨rfl,lead⟩,rfl⟩
  | blocks live => exact ⟨.blocks,.inr ⟨.inl rfl,live⟩,rfl⟩
  | counts live => exact ⟨.counts,.inr ⟨.inr rfl,live⟩,rfl⟩

theorem written (F : Frame H) (ht : t.1.val = 0) (P : Path H t z)
    {w : H.E} {op}
    (ev : H.X.ev w = .own t (t,i) k (.acc ⟨fp,op⟩)) (wr : H.X.Writes w)
    (len : fp.length = 4) (ne : fp ≠ scratch) :
    ∃ y : Buffer, (y = .counter ∧ tid t = 0 ∨ (y=.blocks ∨ y=.counts) ∧ tid t < c.batch) ∧
      Marks P i (write (target y) (cells c p (tid t) y) (payload c (tid t) y)) ∧
      fp = cells c p (tid t) y ∧ k = 0 ∧ op = .write .weak (payload c (tid t) y % 2^32) ∧
      (H.runs t)[i]? = some ⟨[[.acc ⟨fp,op⟩]],[]⟩ := by
  obtain ⟨_,j,eq,hit⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,m,mark,hx,shape⟩ := Prepare.mark P hr (by rintro rfl; simp at hs)
    (reaches_exact F ht P ev)
  have site := allowed hx m r shape _ (List.mem_flatten.mpr
    ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
    (by simpa [Writes,acc?,ev,Warp.writes_mapR] using wr) len ne
  obtain ⟨y,live,rfl⟩ := site.describe
  obtain rfl := shape
  cases k <;> simp at hs
  subst st
  cases j <;> simp at hj
  obtain ⟨rfl,rfl⟩ := hj
  exact ⟨y,live,mark,rfl,rfl,rfl,hr⟩

end Lachesis.FA4SplitContext.Prepare
