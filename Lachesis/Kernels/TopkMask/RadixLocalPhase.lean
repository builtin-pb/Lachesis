import Kernels.TopkMask.RadixUnits
import Kernels.TopkMask.RadixAdjacent
import Kernels.TopkMask.RadixSync

/-! # One lifetime of a CTA-local bin

Apply the interval argument to each add and to the read separately.
An overwrite outside this lifetime must follow each of these events,
without any transitivity assumption on causality. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j u b pc : Nat} {A : Crew T κ c i}
  {Z E F R : H.E} {op : Op Empty .thread}

private theorem same (A : Crew T κ c i) (hj : j < 1024) (hu : u < 1024) (o : Nat) :
    Lane.sharedWord (A.thread j) o = Lane.sharedWord (A.thread u) o :=
  word_eq ((A.launch _ hj).trans (A.launch _ hu).symm) ((A.cta _ hj).trans (A.cta _ hu).symm) _

private theorem excluded (between : A.Between) (hu : u < 256)
    (clear : (A.body u).At d 0 381 Z
      (.acc ⟨Lane.sharedWord (A.thread u) (4*u),.write .weak 0⟩))
    (hj : j < 1024) (lo : 0 < b) (hi : b ≤ 2)
    (target : (A.body j).At d b pc E (.acc ⟨Lane.sharedWord (A.thread j) (4*u),op⟩))
    (writes : H.X.Writes F) (overlap : H.X.Overlap F E) (init : ¬H.X.IsInit F)
    (old : ¬H.X.Cause F Z) (out : F ∉ A.adds d u) (ne : F ≠ Z) (diff : F ≠ E) :
    H.X.Cause E F := by
  have ht := clear.hd
  rcases between (u := j) (j := u) (by omega) hj (o := 4*u) (by omega) (by omega)
      (Nat.add_lt_add_left lo (4+25*d)) (.digit clear) (.digit target)
      F writes overlap init ne diff with h|h|⟨v,hv,m,low,high,op',w,point⟩
  · exact (old h).elim
  · exact h
  cases point with
  | setup => omega
  | pivot => omega
  | @digit d' a site _ _ other =>
    have := other.hb
    obtain rfl : d' = d := by omega
    rcases other.access.bin_writer w (by omega) with ⟨rfl,rfl,eq,small⟩|⟨rfl,val,rfl⟩
    · have := A.lane v hv
      obtain rfl : v = u := by omega
      exact (ne (other.zero_same clear small)).elim
    · exact (out (mem_adds.mpr ⟨v,hv,site,val,⟨other⟩⟩)).elim

private theorem adds_atomic (he : E ∈ A.adds d u) (hf : F ∈ A.adds d u) :
    H.X.AtomicWith E F := by
  obtain ⟨j,hj,_,_,⟨a⟩⟩ := mem_adds.mp he
  obtain ⟨v,hv,_,_,⟨b⟩⟩ := mem_adds.mp hf
  have ha := a.event
  have hb := b.event
  exact (H.gpu_strong ha hb ((A.launch _ hj).trans (A.launch _ hv).symm)
    (by rw [scope?,acc?,ha]; rfl) (by rw [scope?,acc?,hb]; rfl)
    (fun _ _ => A.same hj hv (4*u))).atomic

theorem local_phase (clean : ¬H.X.Failed) (between : A.Between) (ready : A.Ready d 3)
    (hu : u < 256) :
    ∃ R, Phase H.X (Lane.sharedWord (A.thread u) (4*u)) (A.adds d u) (fun _ => 1) R ∧
      H.X.rv R = (A.cells d u).exchange.bin.1.own 0 := by
  have small : u < 1024 := by omega
  let p := ((T (A.thread u)).seq.atRow i).phase
  have first := (A.cells d u).zero_get i p d (A.active hu)
  have last := (A.cells d u).bin_get i p d (A.active hu)
  rw [A.lane u small] at first last
  obtain ⟨Z,⟨clear⟩⟩ := ready u small 0 (by decide) first (k := 0) (l := 0)
    (x := .acc ⟨Lane.sharedWord (A.thread u) (4*u),.write .weak 0⟩) rfl
  obtain ⟨R,⟨read⟩⟩ := ready u small 2 (by decide) last (k := 0) (l := 0)
    (x := .acc ⟨Lane.sharedWord (A.thread u) (4*u),
      .read .weak .ret ((A.cells d u).exchange.bin.1.own 0)⟩) rfl
  have er := read.event
  have ez := clear.event
  have wz : H.X.Writes Z := by rw [Writes,acc?,ez]; rfl
  have nr : ¬H.X.Writes R := by rw [Writes,acc?,er]; intro bad; cases bad
  have no : Z ∉ A.adds d u := by
    intro h
    obtain ⟨_,_,_,_,⟨a⟩⟩ := mem_adds.mp h
    have eq := a.event
    rw [ez] at eq
    cases (Lachesis.Access.mk.inj (Ev.acc.inj (Event.own.inj eq).2.2.2)).2
  have member {E} (h : E ∈ A.adds d u ∨ E = R) :
      ∃ j < 1024, ∃ b, 0 < b ∧ b ≤ 2 ∧ ∃ pc op, Nonempty ((A.body j).At d b pc E
        (.acc ⟨Lane.sharedWord (A.thread j) (4*u),op⟩)) := by
    rcases h with h|rfl
    · obtain ⟨j,hj,pc,_,⟨a⟩⟩ := mem_adds.mp h
      exact ⟨j,hj,1,by decide,by decide,pc,_,⟨a⟩⟩
    · exact ⟨u,small,2,by decide,by decide,439,_,⟨read⟩⟩
  refine ⟨R,⟨⟨rfl,?_,?_,fun _ ha _ hb => adds_atomic ha hb,?_,nr,History.shared_fp er⟩,
    ?_,?_⟩,by rw [rv,acc?,er]; rfl⟩
  · intro l hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rw [H.shared_space]; rfl
  · intro a ha
    obtain ⟨j,hj,_,_,⟨h⟩⟩ := mem_adds.mp ha
    exact ⟨(History.shared_fp h.event).trans (A.same hj small _),_,_,_,_,_,_,_,h.event⟩
  · rw [Reads,acc?,er]; rfl
  · intro a ha
    obtain ⟨j,hj,_,_,⟨h⟩⟩ := mem_adds.mp ha
    exact (Point.digit h).before (.digit read) clean hj small (by omega)
  · intro l hl
    have mem : H.X.In Z l := by rw [In,History.shared_fp ez]; exact hl
    refine ⟨Z,wz,mem,no,?_,.inr ?_,?_⟩
    · intro k _
      rw [wv,acc?,ez]
      change (Val.num 0).part 8 k = some 0
      simp [Val.part,bits]
    · intro e he
      obtain ⟨j,hj,b,lo,_,_,_,⟨h⟩⟩ := member he
      exact (Point.digit clear).before (.digit h) clean small hj (by omega)
    · intro f wf inf notAdd ne
      have common : H.X.Overlap f Z := ⟨l,inf,mem⟩
      by_cases init : H.X.IsInit f
      · exact .inl (H.ok.wf.co_init f Z init wz common ne)
      by_cases old : H.X.Cause f Z
      · exact .inl (H.ok.co_of_cause wf wz common ne old)
      right
      intro e he
      obtain ⟨j,hj,b,lo,hi,_,_,⟨h⟩⟩ := member he
      have here : H.X.In e l := by rw [In,History.shared_fp h.event,A.same hj small]; exact hl
      apply excluded between hu clear hj lo hi h wf ⟨l,inf,here⟩ init old notAdd ne
      rintro rfl
      exact he.elim notAdd (fun h => nr (h ▸ wf))

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.local_phase
