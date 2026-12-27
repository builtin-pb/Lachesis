import Kernels.MoeDispatch.Combine.Frame
import Kernels.MoeDispatch.Combine.Access
import Kernels.MoeDispatch.Meeting

/-! # Recognizing a global event in a recorded instruction -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {i k : Nat} {e : H.E} {r : Record} {x : Ev Location}

def Hit (H : History S C) (t : S.Thread) (i k : Nat) (e : H.E) (r : Record) : Prop :=
  ∃ st x, r.own[k]? = some st ∧ x ∈ st ∧ H.X.ev e = .own t (t,i) k x ∧
    ∃ l ∈ x.fp, H.X.space ((ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte l) = .global

theorem issued (hg : H.Global t i k e) :
    ∃ r, (H.runs t)[i]? = some r ∧ Hit H t i k e r := by
  obtain ⟨⟨x,hx⟩,l,hl,sp⟩ := hg
  obtain ⟨n,j,q,hm⟩ := H.own hx
  obtain rfl : i = n := (Prod.mk.inj q).2
  simp only [ownAt,Option.bind_eq_some_iff] at hm
  obtain ⟨r,hr,s,hs,hx'⟩ := hm
  rw [In,fp_own hx] at hl
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
  exact ⟨r,hr,s,x,hs,List.mem_of_getElem? hx',hx,b,hb,sp⟩

theorem private_space {l : Location} (hi : Static.internal t.1.val l)
    (h : H.X.space ((ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte l) = .global) :
    False := by
  obtain ⟨κ,l⟩ := l
  obtain _|κ := κ
  · cases l <;> simp [Static.internal] at hi
  have eq : κ = t.1.val := by
    unfold Static.internal at hi
    split at hi <;> grind
  subst κ
  rw [H.graph.space] at h
  change S.prog.flat.space (Launches.byte t.1 l) = .global at h
  rw [Launches.space_byte] at h
  cases l <;> simp [Static.internal] at hi
  case byte name at_ off =>
    rcases at_ with _|⟨_,_|_⟩ <;> contradiction
  all_goals contradiction

theorem Hit.private_write (h : Hit H t i k e r)
    (hlocal : Static.Local t.1.val r true) (hw : H.X.Writes e) :
    ∃ off v, H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val 8 off 4,.write .weak v⟩) := by
  obtain ⟨st,x,hs,hx,ev,l,hl,hs'⟩ := h
  cases x with
  | acc a =>
    simp only [Writes,acc?,ev,Option.any_some,Warp.writes_mapR] at hw
    rcases hlocal.2 st (List.mem_of_getElem? hs) a hx hw with yes | ⟨o,v,rfl⟩
    · exact (private_space (t:=t) (yes l hl) hs').elim
    exact ⟨o,v,ev⟩
  | _ => simp [Writes,acc?,ev] at hw

theorem Hit.singleton (h : Hit H t i k e ⟨[[x]],[]⟩) :
    k = 0 ∧ H.X.ev e = .own t (t,i) k x := by
  obtain ⟨st,y,hs,hy,ev,_⟩ := h
  cases k with
  | zero =>
    cases hs
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨rfl,ev⟩
  | succ k => simp at hs

theorem Hit.silent (h : Hit H t i k e ⟨[],[]⟩) : False := by
  obtain ⟨_,_,hs,_⟩ := h
  simp at hs

theorem Hit.empty (h : Hit H t i k e ⟨[[x]],[]⟩) (off : x.fp = []) : False := by
  obtain ⟨st,y,hs,hy,ev,b,hb,_⟩ := h
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
  obtain rfl := List.mem_singleton.mp hy
  rw [off] at hb
  contradiction

theorem Hit.param {p : Var} {o n : Nat} {v : Val}
    (h : Hit H t i k e (argumentRead (S:=S) t.1 p o n v)) (hp : p ∈ S.launches[t.1].d.params) :
    False := by
  obtain ⟨st,y,hs,hy,_,b,hb,sp⟩ := h
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
  obtain rfl := List.mem_singleton.mp hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  have eq := H.param_space _ hp (o+a)
  exact (show Space.param ≠ .global by decide) (eq.symm.trans sp)

theorem Hit.field (hc : t.1.val/8%6 = 5) {o v : Nat}
    (h : Hit H t i k e (Combine.field (S:=S) t.1 o v)) : False :=
  Hit.param h (List.mem_of_getElem? (i:=0) (by rw [H.contract.call,hc]; rfl))

theorem Hit.scalar (hc : t.1.val/8%6 = 5) {a n : Nat}
    (h : Hit H t i k e (Dispatch.scalar (S:=S) t.1 a n)) (lim : a < 7) : False := by
  apply h.param
  apply List.mem_of_getElem? (i:=a)
  rw [H.contract.call,hc]
  interval_cases a <;> rfl

end Lachesis.Dispatch.Combine
