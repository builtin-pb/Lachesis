import Kernels.FA4Backward.Main.Reduce
import Kernels.FA4Backward.Logged

/-! # Positions of the two tensor reads and their stores

The completed log is reversed. Index into its chronological order,
so the positions can be passed directly to `Script.Positions.lookup`.
Writes of the same number to the same address in later tiles have
different positions even when the records are equal.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {i j k m b : Nat} {l log rs : List Record} {p : Fragment} {r : Record}

def width (D : Setup S) (t : S.Thread) := (strip D t 0 0).length
def leading (D : Setup S) (t : S.Thread) := (loadActs t 0 ++ retire D t).length
def stride (D : Setup S) (t : S.Thread) := leading D t + 8*width D t

structure Sent (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment)
    (j b : Nat) (rs : List Record) : Prop where
  store : ∀ z < 2, rs[b+z]? = some (spill t (offset t j z) (p.vector j z))
  issue : warp t = 0 → lane t = leader D t →
    ∃ v, rs[b+5]? = some (bulk D t (source j) (dest D t i j) 1024 v)

structure Captured (D : Setup S) (t : S.Thread) (i m : Nat) (p : Fragment)
    (b : Nat) (rs : List Record) : Prop where
  low : rs[b+2]? = some (tcRead t m 2940 64 p.u)
  high : rs[b+3]? = some (tcRead t (m+1) 2957 96 p.u')
  sent : ∀ j < 8, Sent D t i p j (b+leading D t+j*width D t) rs

private theorem keep (x : l[i]? = some r) : (l++rs)[i]? = some r := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp x).1,x]

private theorem shift (x : rs[i]? = some r) : (l++rs)[l.length+i]? = some r := by
  rw [List.getElem?_append_right (by omega),show l.length+i-l.length = i by omega,x]

private theorem Sent.keep (h : Sent D t i p j b l) : Sent D t i p j b (l++rs) := by
  refine ⟨fun z hz => Reduce.keep (h.store z hz),fun hw hl => ?_⟩
  obtain ⟨v,hit⟩ := h.issue hw hl
  exact ⟨v,Reduce.keep hit⟩

private theorem Sent.shift (h : Sent D t i p j b rs) : Sent D t i p j (l.length+b) (l++rs) := by
  refine ⟨fun z hz => ?_,fun hw hl => ?_⟩
  · rw [Nat.add_assoc]; exact Reduce.shift (h.store z hz)
  obtain ⟨v,hit⟩ := h.issue hw hl
  rw [Nat.add_assoc]
  exact ⟨v,Reduce.shift hit⟩

private theorem Captured.keep (h : Captured D t i m p b l) : Captured D t i m p b (l++rs) :=
  ⟨Reduce.keep h.low,Reduce.keep h.high,fun j hj => (h.sent j hj).keep⟩

private theorem Captured.shift (h : Captured D t i m p b rs) :
    Captured D t i m p (l.length+b) (l++rs) := by
  constructor
  · rw [Nat.add_assoc]; exact Reduce.shift h.low
  · rw [Nat.add_assoc]; exact Reduce.shift h.high
  intro j hj
  rw [Nat.add_assoc l.length b,Nat.add_assoc l.length]
  exact (h.sent j hj).shift

private theorem single (D : Setup S) (t : S.Thread) (i j m : Nat) (p : Fragment)
    (u v w y : Told) (log : List Record) :
    ∃ s, (stripLog D t i j m p u v w y log).reverse = log.reverse ++ s ∧
      s.length = width D t ∧ Sent D t i p j 0 s := by
  by_cases hw : warp t = 0 <;> by_cases hl : lane t = leader D t
  all_goals
    simp only [stripLog,issueLog,writeLog,hw,hl,↓reduceIte,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append]
    refine ⟨_,rfl,?_,⟨?_,?_⟩⟩
    · simp [width,strip,writes4,issueActs,gate,picked,hw,hl]
    · intro z hz; interval_cases z <;> rfl
    · intro a b
      first | contradiction | exact ⟨w,rfl⟩

private theorem Staged.entries {a : Nat} (h : Staged D t i p a l k m log) :
    ∃ s, log.reverse = l.reverse ++ s ∧ s.length = k*width D t ∧
      ∀ j < k, Sent D t i p j (j*width D t) s := by
  induction h with
  | empty => exact ⟨[],by simp,by simp,fun _ he => (Nat.not_lt_zero _ he).elim⟩
  | @record j m log prev u v w y ih =>
    obtain ⟨x,ex,lx,hx⟩ := ih
    obtain ⟨z,ez,lz,hz⟩ := single D t i j m p u v w y log
    refine ⟨x++z,by rw [ez,ex,List.append_assoc],by rw [List.length_append,lx,lz,Nat.succ_mul],?_⟩
    intro j' hj'
    rcases (Nat.le_of_lt_succ hj').lt_or_eq with lt|rfl
    · exact (hx j' lt).keep
    simpa only [lx,Nat.add_zero] using hz.shift (l:=x)

private theorem loaded (D : Setup S) (t : S.Thread) (i m : Nat) (p : Fragment)
    (a u v w y : Told) (log : List Record) :
    ∃ s, (retireLog D t (m+2) u v w y (readLog t i m p a log)).reverse = log.reverse ++ s ∧
      s.length = leading D t ∧ s[2]? = some (tcRead t m 2940 64 p.u) ∧
      s[3]? = some (tcRead t (m+1) 2957 96 p.u') := by
  by_cases hl : lane t = leader D t
  all_goals
    simp only [retireLog,readLog,hl,↓reduceIte,List.reverse_cons,List.append_assoc,List.cons_append,
      List.nil_append]
    refine ⟨_,rfl,?_,rfl,rfl⟩
    simp [leading,loadActs,retire,picked,gate,release,hl]

def loadSlot (t : S.Thread) (i : Nat) :=
  roleSlot t+1+3 + i*(5+8*(afterIssue t 1+1))

theorem Staged.slots {a : Nat} (h : Staged D t i p a l k m log) :
    m = a+k*(afterIssue t 1+1) := by
  induction h with
  | empty => simp
  | @record j m log prev u v w y ih =>
    rw [Nat.succ_mul j]
    by_cases hw : warp t = 0 <;> simp only [afterIssue,hw,↓reduceIte] at ih ⊢ <;> omega

theorem Collected.slots (h : Collected D t i m log) : m = loadSlot t i := by
  induction h with
  | initial => simp [loadSlot]
  | @more i m l n rs prev p a u v w y staged ih =>
    rw [staged.slots,ih,loadSlot,loadSlot,Nat.succ_mul i]
    omega

private theorem Collected.entries (h : Collected D t k m log) :
    ∃ a, log.reverse.length = a+k*stride D t ∧
      ∀ i < k, ∃ p, Captured D t i (loadSlot t i) p (a+i*stride D t) log.reverse := by
  induction h with
  | initial l => exact ⟨l.reverse.length,by simp,fun _ he => (Nat.not_lt_zero _ he).elim⟩
  | @more i m l m' l' prev p a u v w y staged ih =>
    obtain ⟨b,sz,earlier⟩ := ih
    obtain ⟨x,ex,lx,low,high⟩ := loaded D t i m p a u v w y l
    obtain ⟨z,ez,lz,hz⟩ := staged.entries
    rw [ez,ex,List.append_assoc]
    refine ⟨b,?_,?_⟩
    · rw [List.length_append,List.length_append,sz,lx,lz,Nat.succ_mul i (stride D t)]
      unfold stride
      omega
    intro j hj
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with lt|eq
    · obtain ⟨p₁,seen⟩ := earlier j lt
      exact ⟨p₁,seen.keep⟩
    subst j
    have seen : Captured D t i m p 0 (x++z) := by
      refine ⟨keep low,keep high,?_⟩
      intro j hj
      rw [Nat.zero_add,← lx]
      exact (hz j hj).shift
    refine ⟨p,?_⟩
    rw [← prev.slots]
    simpa only [sz,Nat.add_zero] using seen.shift (l:=l.reverse)

theorem finish.entries (h : finish D t log) :
    ∃ a, log.reverse.length = a+work D t*stride D t+(trailer t).length ∧
      ∀ i < work D t, ∃ p, Captured D t i (loadSlot t i) p (a+i*stride D t) log.reverse := by
  obtain ⟨m,l,u,v,col,rfl⟩ := h
  obtain ⟨b,sz,seen⟩ := col.entries
  have tail : ∃ ys, (exitLog t m u v l).reverse = l.reverse ++ ys ∧ ys.length = (trailer t).length := by
    by_cases hw : warp t = 0
    all_goals
      simp only [exitLog,hw,↓reduceIte,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      refine ⟨_,rfl,?_⟩
      simp [trailer,gate,hw]
  obtain ⟨ys,eq,len⟩ := tail
  rw [eq]
  refine ⟨b,by rw [List.length_append,sz,len],?_⟩
  intro i hi
  obtain ⟨p,hit⟩ := seen i hi
  exact ⟨p,hit.keep⟩


/-- The slot used by `Bulk.source` for a particular register. -/
theorem source_slot (hw : warp t < 4) {z : Nat} (hz : z < 2) (hk : k < 4) (j : Nat) :
    4*tid t + 512*z + k < 1024 ∧
    offset t j z + k*4 = source j + 4*(4*tid t + 512*z + k) := by
  unfold warp at hw
  unfold offset
  constructor <;> omega

theorem Sent.store_word (h : Sent D t i p j b log)
    {A : Type} {q : Script A} {H : History S} {f : List A} {atLine : Nat → Nat}
    (trace : q.Positions t m (H.runs t) f log atLine)
    {z : Nat} (hz : z < 2) (hk : k < 4) :
    ownAt H.runs t (atLine (b+z)) 0 k = some (.acc
      ⟨sharedBytes (block t) (offset t j z+k*4) 4,
        .write .weak (p.raw (j*8+z*4+k)%2^32)⟩) := by
  rw [ownAt,trace.lookup (h.store z hz)]
  interval_cases k <;>
    change some (Ev.acc (⟨_,.write .weak ((_ % 2^32)%2^32)⟩ :
      Lachesis.Access Place Empty .thread)) = _ <;>
    rw [Nat.mod_mod] <;> rfl

theorem length (D : Setup S) (t : S.Thread) :
    (program D t).length = 3+work D t*stride D t+(trailer t).length := by
  have stripSize (i j : Nat) : (strip D t i j).length = width D t := by
    by_cases hw : warp t = 0 <;> by_cases hl : lane t = leader D t <;>
      simp [width,strip,writes4,issueActs,gate,picked,hw,hl]
  have stripList (i : Nat) (js : List Nat) :
      (js.flatMap (strip D t i)).length = js.length*width D t := by
    induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.flatMap_cons,List.length_append,stripSize,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  have singleSize (i : Nat) : (iteration D t i).length = stride D t := by
    rw [iteration,List.length_append,strips,stripList,List.length_range']
    rfl
  have cycleList (is' : List Nat) : (is'.flatMap (iteration D t)).length = is'.length*stride D t := by
    induction is' with
    | nil => simp
    | cons i is' ih =>
      rw [List.flatMap_cons,List.length_append,singleSize,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [program,List.length_append,List.length_append,iterations,cycleList,List.length_range',
    ← Nat.add_assoc]
  rfl

/-- Locate an arbitrary query tile in the same action indexing used by
the warp schedule. The three setup records precede the first tile. -/
theorem finish.at_tile {q : Script Act} {front : List Act} {pos : Nat → Nat}
    (h : finish D t log)
    (trace : q.Positions t m rs (front ++ program D t) log.reverse pos)
    (hi : i < work D t) :
    ∃ p, Captured D t i (loadSlot t i) p (front.length+3+i*stride D t) log.reverse := by
  obtain ⟨a,size,seen⟩ := h.entries
  have count := trace.size
  rw [List.length_append,length] at count
  rw [show front.length+3 = a by omega]
  exact seen i hi

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.finish.at_tile
#print axioms Lachesis.Backward.Main.Reduce.Sent.store_word
