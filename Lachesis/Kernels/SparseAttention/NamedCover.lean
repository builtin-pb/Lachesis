import Kernels.SparseAttention.NamedRecord
import Kernels.SparseAttention.NamedRules
import Kernels.SparseAttention.Catalogue

/-! # Every performed named barrier belongs to its CTA plan

The prologue classification covers the first CTA rendezvous and the
register invariant covers all later sites. Both apply to the last
performed event of a partial execution. -/

namespace Lachesis.SparseAttention.Named
open Front History

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i j m n p c : Nat} {r : Rec} {u : Told} {b x : Bar}

theorem classify (past : H.Past t i) (hr : (H.runs t)[i]? = some r) :
    Bare r ∨ ∃ b m p u, Member t b ∧ r = record t m p b u := by
  rcases lt_or_ge i (H.start t) with early|late
  · rcases in_place hr past early with h|⟨_,w,_,_,_,rfl⟩|⟨m,u,_,_,rfl⟩
    · refine .inl ⟨?_,by rw [h.1]; simp⟩
      intro st hs a ha c b hb
      have q : ∀ l ∈ a.fp, Away l := (h.2 st hs (.acc a) ha).1
      exact (q _ hb).1 c b rfl
    · exact .inl ⟨by simp [fresh,mb,smBytesAt,sm],by simp [fresh]⟩
    · exact .inr ⟨.start,m,125,u,H.setup.thread t,rfl⟩
  have len := (List.getElem?_eq_some_iff.mp hr).1.le
  let before := ((H.runs t).take i).drop (H.start t)
  have size : H.start t + before.length = i := by
    simp only [before,List.length_drop,List.length_take,min_eq_left len]
    omega
  obtain ⟨m,hs,hc⟩ := since_bar late past len
  have run := body (rs := before) hs hc (by
    intro n r hr
    unfold before at hr
    rw [List.getElem?_drop,List.getElem?_take] at hr
    split at hr
    · exact hr
    · contradiction) (past.mono (by omega))
  rw [size] at run
  have step := (H.st_tape t).next hr
  obtain ⟨bd,cnt⟩ := counts H.setup hs run (Shield.next_goes H.setup step).1
  rcases resolve H.setup step bd cnt with bare|⟨b,u,mem,eq⟩
  · exact .inl bare
  · exact .inr ⟨b,_,_,u,mem,eq⟩

theorem id_inj (he : b.id = x.id) : b = x := by
  cases b <;> cases x <;> first | rfl | contradiction

private theorem which {a : Access Loc Empty .thread} {pc : Nat}
    (hy : ((record t m pc x u).own[p]?).bind (·[j]?) = some (.acc a))
    (hl : Loc.bar c b.id ∈ a.fp) :
    c = t.1.val ∧ b = x ∧
      (p = 2 ∧ Ev.acc a = arrival c b (u.own 2) ∨
       p = 3 ∧ Ev.acc a = passage c b (u.own 2) (u.own 3)) := by
  rcases p with _|_|_|_|p <;> rcases j with _|_|j <;>
    simp [record,Tree.met,arrival,passage] at hy
  all_goals subst a; simp at hl
  all_goals obtain ⟨rfl,he⟩ := hl; obtain rfl := id_inj he
  all_goals simp [arrival,passage]

theorem covered (H : History k d) (c : Nat) (b : Bar) : Covered H c b := by
  intro e hl not_init
  change Loc.bar c b.id ∈ H.X.fp e at hl
  cases he : H.X.ev e with
  | init l v => exact (not_init ⟨l,v,he⟩).elim
  | unit a x =>
    obtain ⟨t,i,r,y,u,j,z,hy,hr,hz,hn⟩ := CLC.unit_at he
    rw [Exec.fp,he] at hl
    change Loc.bar c b.id ∈ x.fp at hl
    rw [hn.fp.1] at hl
    obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp hz
    rcases classify (H.past_of hy) hr with no|⟨_,_,_,_,_,rfl⟩
    · exact (no.unit st (List.mem_of_getElem? hs) z (List.mem_of_getElem? hz) c b.id hl).elim
    · simp [record] at hs
  | own t q p y =>
    obtain ⟨i,j,rfl,hy⟩ := H.own he
    obtain ⟨r,hr,ht⟩ := Option.bind_eq_some_iff.mp hy
    cases y <;> simp only [Exec.fp,he,Ev.fp] at hl <;> try exact (List.not_mem_nil hl).elim
    case meet l o ins =>
      obtain ⟨_,eq⟩ := H.count hr (l := l) (o := o) (ins := ins) ⟨p,j,ht⟩
      rw [eq] at hl
      simp at hl
    rename_i a
    rcases classify (H.past_of he) hr with no|⟨x,m,pc,u,mem,rfl⟩
    · obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp ht
      exact (no.own st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hz) c b.id hl).elim
    obtain ⟨rfl,rfl,where_⟩ := which (m := m) (u := u) (t := t) (p := p) (j := j)
      (x := x) (pc := pc) (a := a) ht hl
    refine ⟨t,i,u.own 2,u.own 3,⟨rfl,mem,_,hr,rfl,rfl⟩,?_⟩
    rcases where_ with ⟨rfl,eq⟩|⟨rfl,eq⟩
    · left; rw [eq]
    · right; rw [eq]

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.covered
