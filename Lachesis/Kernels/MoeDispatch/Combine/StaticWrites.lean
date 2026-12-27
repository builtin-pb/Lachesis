import Kernels.MoeDispatch.Combine.StaticSuffix
import Kernels.MoeDispatch.Combine.Front
import Kernels.MoeDispatch.Combine.Control
import Kernels.MoeDispatch.Exchange.Combine

/-! # Unconditional classification up to the first possible map read

Before the output pointer load, the only possible global write is the
announcement. At the output pointer the ordinary-prefix and projection
arguments meet. Later shared replies need not yet be justified. -/

namespace Lachesis.Dispatch.Combine.Static
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {i k : Nat} {e : H.E} {r : Record}

def limit (t : S.Thread) := barAt t.2.1.val t.2.2.val (entry t.1.val+14) + 5

def Early (P : H.Prefix t (fun _ => True)) : Prop :=
  ∀ {a k x w}, a < limit (S:=S) t → H.X.ev w = .own t (t,a) k x → a < P.cut

private theorem ready (h : Early P) (he : H.Global t i k e)
    (after : limit (S:=S) t ≤ i) : limit (S:=S) t ≤ P.cut := by
  obtain ⟨⟨x,ev⟩,_⟩ := he
  by_contra! lt
  have before := lt.trans_le after
  obtain ⟨a,_,q,hm⟩ := H.own ev
  obtain rfl : i = a := (Prod.mk.inj q).2
  obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp hm
  have mem := List.getElem?_eq_getElem (before.trans (List.getElem?_eq_some_iff.mp hr).1)
  rcases History.Prefix.refused_or_read checks_none (P.short _ mem) with
    ⟨l,x,ins,eq⟩ | ⟨l,v,eq⟩
  · obtain ⟨_,hw⟩ := H.earlier ev (.inl before) (show ownAt H.runs t P.cut 0 0 = some (.meet l x ins) by rw [ownAt,mem,eq]; rfl)
    exact Nat.lt_irrefl _ (h lt hw)
  · obtain ⟨_,hw⟩ := H.earlier ev (.inl before) (show ownAt H.runs t P.cut 0 0 = some (.acc ⟨l,.read .weak .ret v⟩) by rw [ownAt,mem,eq]; rfl)
    exact Nat.lt_irrefl _ (h lt hw)

private theorem initial_write (hc : t.1.val/8%6 = 5) (he : Access H t i k e)
    (hw : H.X.Writes e) :
    Exchange.Announced H (t.1.val/48) (t.1.val%8) t.2.2.val e ∨
      ∃ off v, H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val 8 off 4,.write .weak v⟩) := by
  cases he with
  | signal lane block pos stage ev =>
    left
    refine ⟨Nat.mod_lt _ (by decide),lane,t,?_,block,rfl,?_⟩
    · unfold launch; omega
    · subst i k; exact ⟨_,ev⟩
  | output _ _ _ _ ev => exact .inr ⟨_,_,ev⟩
  | _ => rename_i ev; simp [Writes,acc?,ev,Op.writes] at hw

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem writes (h : Early P) (hc : t.1.val/8%6 = 5) (he : H.Global t i k e)
    (hw : H.X.Writes e) :
    Exchange.Announced H (t.1.val/48) (t.1.val%8) t.2.2.val e ∨
      ∃ off v, H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val 8 off 4,.write .weak v⟩) := by
  have start := H.combine_text t hc
  obtain ⟨hx,hu⟩ := H.combine_dims t hc
  have ok : AllowsParams (S:=S) t.1 (fun _ => True) := fun _ _ _ _ => trivial
  have meet : AllowsMeet (fun _ => True) := fun _ _ _ _ _ _ => trivial
  obtain ⟨p⟩ := prelude P ok hc
  obtain ⟨a,ha,hit⟩ := issued he
  let b := barAt t.2.1.val t.2.2.val (entry t.1.val+14)
  let n := C.rows (t.1.val/48) (t.1.val%8)
  have event := he.1.choose_spec
  have lt : i < limit (S:=S) t → i < P.cut := fun lt => h lt event
  have names (h' : i < b+5) : P.recd i = a :=
    Option.some.inj ((P.agree _ (lt h')).symm.trans ha)
  by_cases before : i < b
  · rw [← names (by omega)] at hit
    rcases (p.front.path.at_step (Nat.zero_le i) before).2 with eq|mem
    · rw [eq] at hit; exact hit.silent.elim
    exact initial_write hc (front_access hc hit mem) hw
  by_cases hn : n = 0
  · have q := p.front.resume
    rw [show C.rows (t.1.val/48) (t.1.val%8) = 0 from hn] at q
    obtain ⟨v,q⟩ := empty start meet q
    have past : b+3 < P.cut → False := by
      intro lt
      exact P.running _ lt (by rw [Exited,q.here.pc,List.getElem?_eq_none le_rfl])
    have near : i < b+5 := by
      by_contra! ge
      exact past (lt_of_lt_of_le (show b+3 < b+5 by omega) (ready h he ge))
    have last : i < b+3 := (lt near).trans_le (Nat.le_of_not_lt past)
    rw [← names near] at hit
    rcases (q.path.at_step (Nat.le_of_not_lt before) last).2 with eq|mem
    · rw [eq] at hit; exact hit.silent.elim
    rcases List.mem_cons.mp mem with eq|mem
    · rw [(Prod.mk.inj eq).2] at hit; exact hit.barrier.elim
    · rw [(Prod.mk.inj (List.mem_singleton.mp mem)).2] at hit; exact (hit.empty rfl).elim
  have bound : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8) := by unfold n at hn; omega
  obtain ⟨v,q⟩ := select H start ok meet hc rfl rfl hn hu p.front.resume
  by_cases early : i < b+5
  · rw [← names early] at hit
    rcases (q.path.at_step (Nat.le_of_not_lt before) early).2 with eq|mem
    · rw [eq] at hit; exact hit.silent.elim
    rcases List.mem_cons.mp mem with eq|mem
    · rw [(Prod.mk.inj eq).2] at hit; exact hit.barrier.elim
    · rw [(Prod.mk.inj (List.mem_singleton.mp mem)).2] at hit; exact (hit.field hc).elim
  have across := ready h he (Nat.le_of_not_lt early)
  have keep := q.keep (preserved t.2.1.val t.2.2.val (C.tensor (t.1.val/48) (t.1.val%8) 6))
    (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  have ok := local_suffix hc rfl rfl bound hu across keep.here.pc keep.here.kn
    (Nat.le_of_not_lt early) ha
  exact .inr (hit.private_write ok hw)

end Lachesis.Dispatch.Combine.Static
#print axioms Lachesis.Dispatch.Combine.Static.writes
