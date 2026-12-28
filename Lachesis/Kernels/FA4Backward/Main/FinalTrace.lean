import Kernels.FA4Backward.Main.LoadReadBurst
import Kernels.FA4Backward.Main.FinalValues
import Kernels.FA4Backward.Logged

/-! # Positions of a dK or dV transfer in the full run

Locate each recorded burst alongside the matching actions, then
carry the same indices through the script's embedding. In a reducing
lane there are two proxy/barrier entries and a warp election between
the last store and the bulk instruction. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {front : List Act} {m n i pc s : Nat} {x : Grad} {rs log : List Record}

theorem Captured.size (c : Captured t pc x s m rs) :
    rs.length = (burst t pc x s).length := by
  obtain ⟨u,v,w,rfl⟩ := c
  simp [readLog,burst,writes,stores]

theorem Trace.size (c : Trace D t m rs) : rs.length = (path D t).length := by
  obtain ⟨o,l,a,r,b,u,f,v,g,rfl,ho,hl,ha,hr,hb,hu,hf,hv,hg⟩ := c
  simp only [path,List.length_append,ho,hl.size,ha,hr.size,hb,hu.size,hf,hv.size,hg]

/-- Each strip has two matching intervals, one of actions and one of
records. Their start indices agree despite the conditional issues. -/
theorem Trace.slice (c : Trace D t m rs) (hx : x ≠ .q) (hs : s < 2) :
    ∃ (pc k q w : Nat) (fa fb : List Act) (ra rb z : List Record),
      path D t = fa ++ burst t pc x s ++ syncActs t q ++ issue D t w x s ++ fb ∧
      rs = ra ++ z ++ rb ∧ ra.length = fa.length ∧ Captured t pc x s k z ∧
      fa.length = atBurst D t x s := by
  obtain ⟨o,l,a,r,b,u,f,v,g,rfl,ho,hl,ha,hr,hb,hu,hf,hv,hg⟩ := c
  have kv : x = .v ∨ x = .k := by
    cases x <;> first | exact .inl rfl | exact .inr rfl | exact (hx rfl).elim
  rcases kv with rfl|rfl <;> rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · refine ⟨2769,_,2784,2786,opening D t,
      syncActs t 2799 ++ burst t 2800 .v 1 ++ v1 D t ++ burst t 2828 .k 0 ++ k0 D t ++
        burst t 2852 .k 1 ++ k1 D t,o,a ++ r ++ b ++ u ++ f ++ v ++ g,l,?_,?_,ho,hl,rfl⟩
    · simp only [path,v0,List.append_assoc]
    simp only [List.append_assoc]
  · refine ⟨2800,_,2811,2813,opening D t ++ burst t 2769 .v 0 ++ v0 D t,
      (finishStrip t 2819 ++ ready t 120) ++ burst t 2828 .k 0 ++ k0 D t ++
        burst t 2852 .k 1 ++ k1 D t,o ++ l ++ a,b ++ u ++ f ++ v ++ g,r,?_,?_,?_,hr,by simp [atBurst,Nat.add_assoc]⟩
    · simp only [path,v1,List.append_assoc]
    · simp only [List.append_assoc]
    simp only [List.length_append,ho,hl.size,ha]
  · refine ⟨2828,_,2839,2841,opening D t ++ burst t 2769 .v 0 ++ v0 D t ++
      burst t 2800 .v 1 ++ v1 D t,syncActs t 2851 ++ burst t 2852 .k 1 ++ k1 D t,
      o ++ l ++ a ++ r ++ b,f ++ v ++ g,u,?_,?_,?_,hu,by simp [atBurst,Nat.add_assoc]⟩
    · simp only [path,k0,List.append_assoc]
    · simp only [List.append_assoc]
    simp only [List.length_append,ho,hl.size,ha,hr.size,hb]
  · refine ⟨2852,_,2863,2865,opening D t ++ burst t 2769 .v 0 ++ v0 D t ++
      burst t 2800 .v 1 ++ v1 D t ++ burst t 2828 .k 0 ++ k0 D t,
      finishStrip t 2873 ++ [fixed before] ++ [arrive t],o ++ l ++ a ++ r ++ b ++ u ++ f,g,v,?_,rfl,?_,hv,by simp [atBurst,Nat.add_assoc]⟩
    · simp only [path,k1,List.append_assoc]
    simp only [List.length_append,ho,hl.size,ha,hr.size,hb,hu.size,hf]

private theorem center {α : Type} {a b c : List α} {v : α} {j : Nat}
    (h : b[j]? = some v) : (a++b++c)[a.length+j]? = some v := by
  have hj := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega),show a.length+j-a.length = j by omega,h]

private theorem picked_issue {q w : Nat} (hw : warp t%4 = 0) (hl : lane t = leader D t) :
    (syncActs t q ++ issue D t w x s)[3]? = some (reduce D t x s) := by
  unfold issue picked gate
  simp only [hw,hl,↓reduceIte]
  split <;> rfl

variable {acts : S.Thread → List Act} {done : S.Thread → List Record → Prop}
    {pos : Nat → Nat}

/-- The chronological positions in an arbitrary completed log with
the epilogue as suffix. The same embedding maps the bulk action to
its record in the issuing lane. -/
theorem Trace.records (c : Trace D t m rs) (hx : x ≠ .q) (hs : s < 2)
    (index : (schedule acts done t).Positions t n (H.runs t) (front ++ program D t)
      (log ++ rs ++ [exitRecord]) pos) :
    ∃ k pc a u v, a = front.length + atBurst D t x s ∧
      (H.runs t)[pos a]? = some (Reduce.tcRead t k pc (column t x s) u) ∧
      (∀ j < 8, (H.runs t)[pos (a+(j+2))]? =
        some (Reduce.spill t (offset t x j) (vector u v j))) ∧
      (warp t%4 = 0 → lane t = leader D t → ∃ w,
        (H.runs t)[pos (a+(burst t pc x s).length+3)]? =
          some (Reduce.bulk D t (src t x) (dest D t x s) 4096 w)) := by
  have size := index.size
  rw [List.length_append,program,List.length_append,List.length_append,List.length_append,c.size] at size
  have eq : front.length = log.length := by simp only [List.length_cons,List.length_nil] at size; omega
  obtain ⟨pc,k,q,w,fa,fb,ra,rb,z,pathEq,recEq,len,cap,ordinal⟩ := c.slice hx hs
  obtain ⟨u,v,read,stores⟩ := cap.records
  refine ⟨k,pc,(front++fa).length,u,v,by rw [List.length_append,ordinal],?_,?_,?_⟩
  · apply index.lookup
    rw [recEq,show log ++ (ra ++ z ++ rb) ++ [exitRecord] =
      (log++ra) ++ z ++ (rb++[exitRecord]) by simp only [List.append_assoc],
      show (front++fa).length = (log++ra).length+0 by simp only [List.length_append,eq,len,Nat.add_zero]]
    exact center read
  · intro j hj
    apply index.lookup
    rw [recEq,show log ++ (ra ++ z ++ rb) ++ [exitRecord] =
      (log++ra) ++ z ++ (rb++[exitRecord]) by simp only [List.append_assoc],
      show (front++fa).length = (log++ra).length by simp only [List.length_append,eq,len]]
    exact center (stores j hj)
  intro hw hl
  have act : (front ++ program D t)[(front++fa).length+(burst t pc x s).length+3]? =
      some (reduce D t x s) := by
    rw [program,pathEq,show front ++ (fa ++ burst t pc x s ++ syncActs t q ++
      issue D t w x s ++ fb ++ [fixed exitRecord]) =
      (front ++ fa ++ burst t pc x s) ++ (syncActs t q ++ issue D t w x s) ++
        (fb ++ [fixed exitRecord]) by simp only [List.append_assoc],
      ← List.length_append]
    exact center (picked_issue hw hl)
  obtain ⟨r,_,hr,form,_⟩ := index.seen _ _ act
  obtain ⟨y,rfl⟩ := form.1.1
  exact ⟨y,hr⟩

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.Trace.records
