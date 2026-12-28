import Kernels.FA4SplitContext.CombineHeap
import Kernels.FA4SplitContext.PrepareSound
import Kernels.FA4SplitContext.PrepareAcross

/-! # The combine grid's memory operations

Ordinary global, parameter and resource accesses use the scheduler's
operation proofs. Dynamic shared data belong to the issuing CTA, even
when cp.async writes a slot. -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec
open Dispatch (Location)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Location}
  {y : Ev Location} {i k off n : Nat}

def Here (H : History c S p f a) (w : H.E) (l : Location) : Prop :=
  (∃ x n, l = Shared.addr x n) ∧ H.X.originCta w = H.X.home l

theorem Here.space (h : Here H w l) : H.X.space l = .shared := by
  obtain ⟨⟨_,_,rfl⟩,_⟩ := h
  simp only [Shared.addr,H.graph.space,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem here (ht : t.1.val = 2) (who : H.X.thOf w = some t)
    (fp : H.X.fp w = localBytes t off n) (hit : H.X.In w l) : Here H w l := by
  rw [In,fp] at hit
  obtain ⟨_,_,rfl⟩ := (Shared.member ht).mp hit
  refine ⟨⟨_,_,rfl⟩,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | own =>
    simp only [originCta,ctaOf,ev,who,H.cta_location,ht,home]
    rfl
  | unit i b =>
    obtain ⟨u,i,r,y,hr,hu,issue⟩ := H.issuer ev
    obtain rfl : u=t := by simpa [thOf,ev,issue] using who
    rw [originCta,ev]
    simp only [ctaOf,issue,thOf,Option.map_some,Option.getD_some,H.cta_location,ht,home]
    rfl

structure Proper (H : History c S p f a) (w : H.E) : Prop where
  defined : ∀ op ∈ H.X.acc? w, op.2.defined = true
  phase : ¬H.X.mbUpdate w
  free : H.X.Writes w → (H.X.wv w).owed = false
  area : ∀ l, H.X.In w l → H.X.space l = .global ∨ H.X.space l = .param ∨
      Here H w l ∨ H.X.space l = .res
  writes : H.X.Writes w → ∀ l, H.X.In w l →
      ((∃ n, H.X.wv w = .num n) ∧ (H.X.space l = .global ∨ Here H w l)) ∨
      (H.X.Reads w ∧ H.X.space l = .res)

namespace Proper

theorem lift (ht : t.1.val = 2) (who : H.X.thOf w = some t)
    (ok : Prepare.Proper H w) : Proper H w := by
  have dis (l) (h : H.X.In w l) : l ∈ Prepare.scratch → Here H w l := by
    intro hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    have := H.address_tag who h
    simp [ht] at this
  refine ⟨ok.defined,ok.phase,ok.free,?_,?_⟩
  · exact fun l h => (ok.area l h).imp_right (Or.imp_right (Or.imp_left (dis l h)))
  intro wr l h
  exact (ok.writes wr l h).imp_left (And.imp_right (Or.imp_right (dis l h)))

theorem empty (ev : H.X.ev w = .own t (t,i) k y)
    (nil : y.fp = []) (none : ∀ a, y ≠ .acc a) : Proper H w := by
  have no : ¬H.X.Writes w := by
    cases y with
    | acc => exact (none _ rfl).elim
    | _ => simp [Writes,acc?,ev]
  refine ⟨?_,?_,fun h => (no h).elim,?_,fun h => (no h).elim⟩
  · cases y with
    | acc => exact (none _ rfl).elim
    | _ => simp [acc?,ev]
  · cases y with
    | acc => exact (none _ rfl).elim
    | _ => simp [mbUpdate,upd?,acc?,ev]
  intro l h
  simp [In,fp_own ev,nil] at h

theorem nonlocal (h : Proper H w) (hit : H.X.In w l) : H.X.space l ≠ .local := by
  rcases h.area _ hit with sp|sp|hl|sp
  · rw [sp]; simp
  · rw [sp]; simp
  · rw [hl.space]; simp
  · rw [sp]; simp

theorem lifetime (h : Proper H w) (l : Location) : ¬H.X.Remote w l := by
  rintro ⟨_,hit,place,remote⟩
  rcases h.area _ hit with sp|sp|hl|sp
  · simp [sp] at place
  · simp [sp] at place
  · exact remote hl.2
  · simp [sp] at place

theorem blind (h : Proper H w) (wr : H.X.Writes w) (nr : ¬H.X.Reads w)
    (hit : H.X.In w l) : H.X.space l = .global ∨ Here H w l :=
  ((h.writes wr _ hit).resolve_right (fun v => nr v.1)).2

theorem object (h : Proper H w) (wr : H.X.Writes w) (obj : (H.X.wv w).obj)
    (hit : H.X.In w l) : H.X.space l = .res := by
  rcases h.writes wr _ hit with ⟨⟨_,num⟩,_⟩|⟨_,sp⟩
  · rw [num] at obj
    cases obj
  exact sp

end Proper
end Lachesis.FA4SplitContext.Combine
