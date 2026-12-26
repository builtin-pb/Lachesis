import Kernels.TopkMask.RangeOverlap
import Kernels.TopkMask.RadixSame
import Kernels.TopkMask.RadixPoint
import Kernels.TopkMask.DigitClock

/-! # From actual instructions to a transfer

The CTA barrier order excludes every write outside the closed
interval of the store and the read. Within it we must identify the
one possible thread and instruction. -/

namespace Lachesis.TopkMask.Radix
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j u b b' pc q o n m : Nat}
  {E R : H.E} {t v : S.Thread} {val : Val}

theorem word_eq (hk : t.1 = v.1) (hc : t.2.1.val = v.2.1.val) (o : Nat) :
    Lane.sharedWord t o = Lane.sharedWord v o := by
  unfold Lane.sharedWord
  rw [hc,congrArg Fin.val hk]

theorem word_transfer {p k p' l}
    (he : H.X.ev E = .own t p k (.acc ⟨Lane.sharedWord t o,.write .weak n⟩))
    (hr : H.X.ev R = .own v p' l (.acc ⟨Lane.sharedWord v o,.read .weak .ret val⟩))
    (hk : t.1 = v.1) (hc : t.2.1.val = v.2.1.val)
    (bound : n < 2^32) (read : Loaded 4 val m) (cause : H.X.Cause E R)
    (outside : ∀ a, H.X.Writes a → H.X.Overlap a R → ¬H.X.IsInit a → a ≠ E → a ≠ R →
      H.X.Cause a E ∨ H.X.Cause R a) : Transfer H.X n m ∧ val = .num n := by
  have fp : H.X.fp E = H.X.fp R := by rw [History.shared_fp he, History.shared_fp hr, word_eq hk hc]
  have len : (H.X.fp R).length = 4 := by rw [History.shared_fp hr]; rfl
  have bits : ∀ l ∈ H.X.fp R, (H.X.space l).bits = 8 := by
    rw [History.shared_fp hr]
    intro l hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rw [H.shared_space]
    rfl
  refine ⟨⟨bound,E,R,_,_,_,_,_,_,_,_,_,he,hr,read,fp,len,bits,cause,outside⟩,?_⟩
  have last := LemLast.rv_last H.ok (by rw [Reads,acc?,hr]; rfl) (not_init_own hr)
    (by rw [Writes,acc?,he]; rfl) fp (not_init_own he)
    (by rintro rfl; rw [hr] at he; cases he) cause outside
    (.inr ⟨n,8,by rw [wv,acc?,he]; rfl,bits,by rw [len]; exact bound⟩)
  simpa [rv,wv,acc?,hr,he,Op.rv?] using last

namespace Crew

def Writers (A : Crew T κ c i) (d : Nat) : Prop :=
  ∀ {j u b b' pc q o n : Nat} {E R : H.E} {val : Val},
    j < 1024 → u < 1024 → 1024 ≤ o → b < b' →
    (A.body j).At d b pc E (.acc ⟨Lane.sharedWord (A.thread j) o,.write .weak n⟩) →
    (A.body u).At d b' q R (.acc ⟨Lane.sharedWord (A.thread u) o,.read .weak .ret val⟩) →
    ∀ f, H.X.Writes f → H.X.Overlap f R → ¬H.X.IsInit f → f ≠ E → f ≠ R →
      H.X.Cause f E ∨ H.X.Cause R f ∨
      ∃ v < 1024, ∃ a, b ≤ a ∧ a ≤ b' ∧ ∃ (p : Nat) (op : Op Empty .thread), op.writes ∧
        Nonempty ((A.body v).At d a p f (.acc ⟨Lane.sharedWord (A.thread v) o,op⟩))

variable {A : Crew T κ c i}

theorem Between.writers (all : A.Between) (d : Nat) : A.Writers d := by
  intro j u b b' pc q o n E R val hj hu _ lt store load f hw overlap hi ne nr
  have bound : o < 2080 := by
    by_cases h : 2048 ≤ o
    · have := store.access.pair_writer rfl h
      omega
    · omega
  rcases all hj hu bound store.access.aligned (Nat.add_lt_add_left lt (4+25*d))
      (.digit store) (.digit load) f hw overlap hi ne nr with
    h|h|⟨v,hv,m,hm,hm',op,write,other⟩
  · exact .inl h
  · exact .inr (.inl h)
  right; right
  have hd := store.hd
  have hb := load.hb
  cases other with
  | setup => omega
  | pivot => omega
  | @digit d' a p _ _ event =>
    have := event.hb
    obtain rfl : d' = d := by omega
    exact ⟨v,hv,a,by omega,by omega,p,op,write,⟨event⟩⟩

theorem transfer (clean : ¬H.X.Failed) (writers : A.Writers d)
    (hj : j < 1024) (hu : u < 1024) (lo : 1024 ≤ o) (lt : b < b')
    (store : (A.body j).At d b pc E (.acc ⟨Lane.sharedWord (A.thread j) o,.write .weak n⟩))
    (load : (A.body u).At d b' q R (.acc ⟨Lane.sharedWord (A.thread u) o,.read .weak .ret val⟩))
    (bound : n < 2^32) (read : Loaded 4 val m)
    (only : ∀ v < 1024, ∀ a, b ≤ a → a ≤ b' → ∀ p (op : Op Empty .thread), op.writes →
      ∀ f, (A.body v).At d a p f (.acc ⟨Lane.sharedWord (A.thread v) o,op⟩) →
      v = j ∧ a = b ∧ p = pc) : Transfer H.X n m := by
  have hk := (A.launch j hj).trans (A.launch u hu).symm
  have hc := (A.cta j hj).trans (A.cta u hu).symm
  refine (word_transfer store.event load.event hk hc bound read
    (store.before load clean hk hc lt ?_) ?_).1
  · rw [address,address,store.event,load.event]
    simp only [Ev.fp,word_eq hk hc]
  intro f hw overlap hi ne nr
  rcases writers hj hu lo lt store load f hw overlap hi ne nr with
    h|h|⟨v,hv,a,ha,hb,p,op,write,⟨other⟩⟩
  · exact .inl h
  · exact .inr h
  have hi : b ≠ 1 := by
    by_cases scan : o < 2048
    · rcases (store.access.scan_writer rfl lo scan).2.2 with h|⟨a,_,h,_⟩ <;> omega
    · have := store.access.pair_writer rfl (by omega)
      omega
  obtain ⟨rfl,rfl,rfl⟩ := only v hv a ha hb p op write f other
  exact (ne (store.same_write other rfl hi).symm).elim

end Crew
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Crew.transfer
