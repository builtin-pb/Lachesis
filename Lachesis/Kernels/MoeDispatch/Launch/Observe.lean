import Kernels.MoeDispatch.Global
import Kernels.MoeDispatch.Launch.Exit
import Kernels.MoeDispatch.Launch.Scalar
import Kernels.MoeDispatch.Meeting

/-! # Find the component of a vector named by a global event -/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {i j k a o n : Nat}
    {e : H.E} {v : Told} {r : Record} {x : Ev Location}

structure Seen (H : History S C) (t : S.Thread) (i k : Nat) (e : H.E) (r : Record) : Prop where
  loc : ∃ l, H.X.In e l ∧ H.X.space l = .global
  event : ∃ x, H.X.ev e = .own t (t,i) k x ∧ ∃ j : Nat, (r.own[k]?).bind (·[j]?) = some x

theorem Global.seen {allow : Record → Prop} {P : H.Prefix t allow} {m n rs}
    (g : H.Global t i k e) (ha : P.Aligned)
    (p : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs) :
    (i,P.recd i) ∈ rs ∧ H.Seen t i k e (P.recd i) := by
  obtain ⟨⟨x,ev⟩,loc⟩ := g
  obtain ⟨u,hu⟩ := P.own ha ev
  refine ⟨?_,loc,x,ev,u,hu⟩
  apply (p.path.at_step (Nat.zero_le _) ((ha.seen ev).trans_le (P.upper p))).2.resolve_left
  intro empty
  rw [empty] at hu
  simp at hu

namespace Seen

theorem singleton (h : H.Seen t i k e ⟨[[x]],[]⟩) : k = 0 ∧ H.X.ev e = .own t (t,i) k x := by
  obtain ⟨y,hy,(_|j),hit⟩ := h.event <;> cases k <;> simp at hit
  exact ⟨rfl, by rwa [hit]⟩

theorem invisible (h : H.Seen t i k e ⟨[[x]],[]⟩) (hx : x.fp = []) : False := by
  obtain ⟨l,mem,_⟩ := h.loc
  rw [In,fp_own h.singleton.2,hx] at mem
  simp at mem

theorem admission_false (h : H.Seen t i k e r) (m : (i,r) ∈ admission j) : False := by
  unfold admission at m
  split at m
  · contradiction
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
  exact h.invisible rfl

theorem param_false (h : H.Seen t i k e (scalar (S := S) t.1 j n))
    (hj : j < S.launches[t.1].d.params.length) : False := by
  obtain ⟨l,mem,space⟩ := h.loc
  have ev := h.singleton.2
  let p := S.launches[t.1].d.params.getD j default
  have hf : H.X.fp e = paramBytes (S := S) t.1 p 0 n := by
    rw [fp_own ev]
    simp only [Ev.fp, paramBytes, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hp : p ∈ S.launches[t.1].d.params := by
    rw [show p = S.launches[t.1].d.params[j] by
      simp only [p,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]]
    exact List.getElem_mem hj
  rw [In,hf,paramBytes] at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rw [H.param_space t.1 hp] at space
  cases space

theorem read {s : Strength Rd}
    (h : H.Seen t i k e (readVec (heapVec t.1.val a o 4 n) s v)) :
    k = 0 ∧ ∃ c < n, H.X.ev e = .own t (t,i) k
      (.acc ⟨heapBytes t.1.val a (o+4*c) 4,.read s .ret (v.own c)⟩) := by
  obtain ⟨x,ev,j,mem⟩ := h.event
  cases k <;> simp only [readVec,List.getElem?_cons_zero,List.getElem?_cons_succ,
    List.getElem?_nil,Option.bind_some,Option.bind_none,reduceCtorEq] at mem
  · rw [List.getElem?_map,Option.map_eq_some_iff] at mem
    obtain ⟨⟨ls,b⟩,here,rfl⟩ := mem
    rw [List.getElem?_zipIdx,Option.map_eq_some_iff] at here
    obtain ⟨l,hl,eq⟩ := here
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [AllReduce.heapVec,List.getElem?_map,Option.map_eq_some_iff] at hl
    obtain ⟨c,hc,rfl⟩ := hl
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hc
    rw [List.getElem_range,Nat.mul_comm j 4,Nat.zero_add] at ev
    exact ⟨rfl,j,by simpa using hj,ev⟩

theorem write {s : Strength Wr} {xs : List Nat}
    (h : H.Seen t i k e (writeVec (heapVec t.1.val a o 4 n) s 4 xs)) :
    k = 0 ∧ ∃ c < n, ∃ z, xs[c]? = some z ∧ H.X.ev e = .own t (t,i) k
      (.acc ⟨heapBytes t.1.val a (o+4*c) 4,.write s (z % 2^32)⟩) := by
  obtain ⟨x,ev,j,mem⟩ := h.event
  cases k <;> simp only [writeVec,List.getElem?_cons_zero,List.getElem?_cons_succ,
    List.getElem?_nil,Option.bind_some,Option.bind_none,reduceCtorEq] at mem
  · rw [List.getElem?_map,Option.map_eq_some_iff] at mem
    obtain ⟨⟨ls,z⟩,here,rfl⟩ := mem
    obtain ⟨hl,hz⟩ := List.getElem?_zip_eq_some.mp here
    rw [AllReduce.heapVec,List.getElem?_map,Option.map_eq_some_iff] at hl
    obtain ⟨c,hc,rfl⟩ := hl
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hc
    rw [List.getElem_range,Nat.mul_comm j 4] at ev
    exact ⟨rfl,j,by simpa using hj,z,hz,ev⟩

theorem read1 {s : Strength Rd}
    (h : H.Seen t i k e (readVec (heapVec t.1.val a o 4 1) s v)) :
    k = 0 ∧ H.X.ev e = .own t (t,i) k
      (.acc ⟨heapBytes t.1.val a o 4,.read s .ret (v.own 0)⟩) := by
  obtain ⟨stage,c,hc,ev⟩ := h.read
  obtain rfl : c = 0 := by omega
  exact ⟨stage,ev⟩

theorem write1 {s : Strength Wr} {z : Nat}
    (h : H.Seen t i k e (writeVec (heapVec t.1.val a o 4 1) s 4 [z])) :
    k = 0 ∧ H.X.ev e = .own t (t,i) k
      (.acc ⟨heapBytes t.1.val a o 4,.write s (z%2^32)⟩) := by
  obtain ⟨stage,c,hc,y,hy,ev⟩ := h.write
  obtain rfl : c = 0 := by omega
  obtain rfl : z = y := Option.some.inj hy
  exact ⟨stage,ev⟩

theorem barrier_false {m pc : Nat} (h : H.Seen t i k e (barrier (S := S) t m pc v)) : False := by
  obtain ⟨x,ev,j,mem⟩ := h.event
  obtain ⟨l,hl,sp⟩ := h.loc
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp mem
  rw [In,fp_own ev] at hl
  obtain ⟨l,loc,rfl⟩ := List.mem_map.mp hl
  have either : l = (S.prog.env t).meet full m ∨ l = (S.prog.env t).bar 0 := by
    have entry := List.mem_of_getElem? hs
    have found := List.mem_of_getElem? hx
    simp only [barrier,rendezvous,barEvs,ite_true,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false] at entry
    rcases entry with (rfl|rfl)|(rfl|rfl) <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    all_goals first
      | (subst x; simp only [Ev.fp,List.mem_singleton] at loc; exact Or.inl loc)
      | (subst x; simp only [Ev.fp,List.mem_singleton] at loc; exact Or.inr loc)
      | (rcases found with rfl|rfl <;> exact Or.inl (List.mem_singleton.mp loc))
  rw [H.graph.space] at sp
  rcases either with hm|hb
  · rw [hm,History.meet] at sp
    change S.prog.flat.space (Launches.byte t.1 (.meet t.2.1.val (t.2.2.val/32) full m)) = .global at sp
    rw [Launches.space_byte] at sp
    cases sp
  · rw [hb,History.bar] at sp
    change S.prog.flat.space (Launches.byte t.1 (.bar t.2.1.val 0)) = .global at sp
    rw [Launches.space_byte] at sp
    cases sp

end Seen
end Lachesis.Dispatch.History
