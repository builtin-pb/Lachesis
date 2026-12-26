import Kernels.TopkMask.RadixTeam
import Kernels.TopkMask.RangeStore

/-! # The global increments and load in one digit

The three raw instruction footprints coincide before renaming. Once
renamed, they name the same four bytes in the cached allocation
across launches. Atomic increments are strong at GPU scope. -/

namespace Lachesis.TopkMask.Radix.Team
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {g i d u a : Nat} {A : Team T κ g i}
  {E R : H.E} {x : Ev (Option Nat × Loc)}

def raw (κ g i d u : Nat) : List (Option Nat × Loc) :=
  (List.range 4).map fun b => (some κ,.heap 0 (3104*g + (4*u + 1024*((4*i+d)%3)) + b))

theorem raw_eq (A : Team T κ g i) (a i' d : Nat) (hu : u < 256) :
    stateWord ((A a).thread u) (Scan.offset ((A a).thread u) ((4*i'+d)%3)) =
      raw κ.val g i' d u := by
  unfold stateWord Scan.offset
  rw [(A a).cta _ (by omega),(A a).lane _ (by omega),
    show (3*g+a%3)/3 = g by omega]
  exact congrArg (fun k : Fin S.launches.length => raw k.val g i' d u)
    ((A a).launch _ (by omega))

theorem raw_fp {t : S.Thread} {q k op}
    (h : H.X.ev E = .own t q k (.acc ⟨raw κ.val g i d u,op⟩)) :
    H.X.fp E = Team.fp g i d u := by
  obtain ⟨_,call⟩ := H.call κ
  rw [fp_own h]
  simp only [Ev.fp,raw,Team.fp,List.map_map]
  exact List.map_congr_left fun b _ => call.byte 0 _

theorem increment (hu : u < 256) (h : E ∈ A.sent d u) :
    ∃ t : S.Thread, t.1 = κ ∧ ∃ q k v,
      H.X.ev E = .own t q k (.acc ⟨raw κ.val g i d u,
        .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [A.count d u E] 4)
          (some .ret) v⟩) := by
  obtain ⟨_,_,⟨e⟩⟩ := sent_at h
  obtain ⟨_,_,_,op⟩ := ((A (A.sender d u E)).cells d u).published_only e.hit
  have member := Lane.mem_flat e.own
  rw [op,A.raw_eq _ i d hu] at member
  let B := A (A.sender d u E)
  have hx := List.mem_singleton.mp member
  exact ⟨_,B.launch u (by omega),_,_,(B.cells d u).exchange.old,
    e.event.trans (congrArg (Event.own _ _ _) hx)⟩

theorem read (hu : u < 256) (h : ((A a).body u).At d 5 466 R x) :
    x = .acc ⟨raw κ.val g i d u,
      .read .weak .ret (((A a).cells d u).exchange.source.1.own 0)⟩ := by
  let phase := ((T ((A a).thread u)).seq.atRow i).phase
  let data := (A a).cells d u
  have first := (data.seed_get i phase d ((A a).active hu)).1
  have shape := (data.writer_unique h.hit first h.hb (by decide)).2
  have member := Lane.mem_flat h.own
  rw [shape,A.raw_eq a i d hu] at member
  exact List.mem_singleton.mp member

theorem bin (_ha : a < 3) (hu : u < 256) (h : ((A a).body u).At d 5 466 R x) :
    Bin H.X (Team.fp g i d u) (A.sent d u) (A.count d u) R := by
  obtain rfl := read hu h
  have he := h.event
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rw [H.heap_global]; rfl
  · intro e m
    obtain ⟨_,_,_,_,_,add⟩ := increment hu m
    exact ⟨raw_fp add,_,_,_,_,_,_,_,add⟩
  · intro e m f n
    obtain ⟨_,hk,_,_,_,le⟩ := increment hu m
    obtain ⟨_,hl,_,_,_,ri⟩ := increment hu n
    exact (H.gpu_strong le ri (hk.trans hl.symm)).atomic
  · have nr : ¬H.X.Writes R := by rw [Writes,acc?,he]; intro bad; cases bad
    exact ⟨by rw [Reads,acc?,he]; rfl,nr,raw_fp he⟩

end Lachesis.TopkMask.Radix.Team
#print axioms Lachesis.TopkMask.Radix.Team.bin
