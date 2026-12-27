import Kernels.SparseAttention.RequiredVisit

/-! # The CTA route in scheduling order -/

namespace Lachesis.SparseAttention.Progress
open Front

structure Job where
  r : Nat
  p : Nat
  I : Nat

def Job.endTile (k : KLaunch) (z : Job) := z.I + tiles k z.r

def route (k : KLaunch) : Nat → Nat → Nat → List Nat → List Job
  | _,_,_,[] => []
  | r,p,I,raw::xs =>
    ⟨r,p,I⟩ :: route k ((clcAnswer k.clusters raw).bind id |>.getD 0) (p+1) (I+tiles k r) xs

variable {k : KLaunch} {s q L r p I : Nat} {xs : List Nat}

theorem on_route (v : Visit k s q L xs r p I) : ⟨r,p,I⟩ ∈ route k s q L xs := by
  induction v with
  | here => exact .head _
  | later ans _ ih =>
    rw [route,ans]
    exact .tail _ ih

theorem visit {z : Job} (jobs : Jobs k s xs) (mem : z ∈ route k s q L xs) :
    Visit k s q L xs z.r z.p z.I := by
  induction jobs generalizing q L with
  | stop =>
    rw [route,route] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .here
  | next _ ans _ _ ih =>
    rw [route,ans] at mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact .here
    · exact .later ans (ih tail)

theorem consecutive (v : Visit k s q L xs r p I) (hp : q < p) :
    ∃ r' I', Visit k s q L xs r' (p-1) I' ∧ I'+tiles k r' = I := by
  induction v with
  | here => omega
  | @later s q L raw j r p I xs ans next ih =>
    by_cases h : q+1 < p
    · obtain ⟨a,b,u,eq⟩ := ih h
      exact ⟨_,_,.later ans u,eq⟩
    have eq := next.bounds.1
    have e : p-1 = q := by omega
    refine ⟨s,L,by rw [e]; exact .here,?_⟩
    cases next with
    | here => rfl
    | later _ tail => have := tail.bounds.1; omega

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.visit
