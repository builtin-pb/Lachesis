import Kernels.FA4SplitContext.W15RegFile
import Kernels.FA4SplitContext.W15Heap

/-! # Atomic pairs on adjustments and ticket allocation -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w d : H.E} {x g pc i j k : Nat}
  {l : Location} {v : Val}

theorem Adjusted.atomic (hw : Adjusted H x g pc i w)
    (hd : Adjusted H x g pc j d) : H.X.AtomicWith w d := by
  obtain ⟨_,_,_,_,ew⟩ := hw
  obtain ⟨_,_,_,_,ed⟩ := hd
  exact .inr ⟨by rw [obj,acc?,ew]; rfl, by rw [obj,acc?,ed]; rfl,
    fun _ => by rw [In,In,fp_own ew,fp_own ed]; rfl⟩

theorem group_atomic {site : Nat → Nat}
    (A : ∀ u : S.Thread, u.1.val=1 → RegisterLane H u (site (u.2.2.val/128)))
    (wr : H.X.Writes w) (mem : H.X.IsMemOp d) (ni : ¬H.X.IsInit w) (nd : ¬H.X.IsInit d)
    (hit : H.X.In w (some 1,.wg x g)) (atD : H.X.In d (some 1,.wg x g)) :
    H.X.AtomicWith w d := by
  have both {e : H.E} (op : H.X.IsMemOp e) (ne : ¬H.X.IsInit e)
      (at_ : H.X.In e (some 1,.wg x g)) : ∃ i, Adjusted H x g (site g) i e := by
    obtain ⟨u,hu,hx,hg,he⟩ := describe A op at_ ne
    have adj := he.adjusted hu
    rw [hx,hg] at adj
    exact ⟨_,adj⟩
  obtain ⟨_,hw⟩ := both (.inr wr) ni hit
  obtain ⟨_,hd⟩ := both mem nd atD
  exact hw.atomic hd

theorem Updated.launch (hw : Updated H w) : H.X.launchAt w = 1 := by
  obtain ⟨u,_,_,hu,_,ev⟩ := hw
  rw [← hu,← H.launch u]
  unfold Exec.launchAt Exec.cluOf Exec.launchOf Exec.ctaOf
  rw [ev,show H.X.thOf w = some u by simp [thOf,ev]]

theorem Updated.atomic (hw : Updated H w) (hd : Updated H d) : H.X.AtomicWith w d := by
  have eq : H.X.deviceOf w = H.X.deviceOf d := by
    rw [deviceOf,deviceOf,hw.launch,hd.launch]
  obtain ⟨_,_,_,_,_,ew⟩ := hw
  obtain ⟨_,_,_,_,_,ed⟩ := hd
  unfold update at ew ed
  exact .inl (.of_acc ew ed (.inr
    ⟨by simp [ScopeIncludes,scope?,acc?,ew,Op.scope?,Op.mapR,eq],
     by simp [ScopeIncludes,scope?,acc?,ed,Op.scope?,Op.mapR,eq]⟩))

def CounterReaders (H : History c S p f a) :=
  ∀ e l, H.X.Reads e → H.X.In e (none,l) → l ∈ arrayBytes c p.ℓ .counter 0 4 →
    (H.X.ctaOf e).1=1 → H.X.Writes e


theorem counter_atomic (D : Domains H) (C : CounterReaders H)
    (ht : t.1.val=1) (ev : H.X.ev w = .own t (t,i) k (update c p v))
    (mem : H.X.IsMemOp d) (nd : ¬H.X.IsInit d) (launch : (H.X.ctaOf d).1 = 1)
    (hit : H.X.In w l) (atD : H.X.In d l) : H.X.AtomicWith w d := by
  unfold update at ev
  have hl := hit
  rw [In,word_fp (x:=.counter) (b:=0) le_rfl ev] at hl
  obtain ⟨_,byte,rfl⟩ := List.mem_map.mp hl
  have wr : H.X.Writes w := by rw [Writes,acc?,ev]; rfl
  have wd : H.X.Writes d := mem.elim (fun rd => C d _ rd atD byte launch) id
  have hw : Updated H w := D.counter _ _ wr (not_init_own ev) hit byte
    (by rw [ctaOf_own ev,H.cta_location,ht]; exact Nat.one_ne_zero)
  have hd : Updated H d := D.counter _ _ wd nd atD byte (by omega)
  exact hw.atomic hd

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.group_atomic
#print axioms Lachesis.FA4SplitContext.W15.counter_atomic
