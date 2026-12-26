import Kernels.TopkMask.RadixGlobalBound
import Kernels.TopkMask.RadixLoad

/-! # From local counts to a global count

Each positive block count is published precisely once. The branch
skipping a zero count is tested on the same register used by the
increment. The three contributions need not be ordered. -/

namespace Lachesis.TopkMask.Radix.Team
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {g i d u a n p m : Nat} {A : Team T κ g i} {x : Nat → Nat}

theorem positive (ha : a < 3) (hu : u < 256)
    (count : loaded ((A a).cells d u).exchange.bin 0 = blockCount S.launches[κ].ℓ x d p u a)
    (ready : (A a).Ready d 3) :
    blockCount S.launches[κ].ℓ x d p u a ≠ 0 ↔ ∃ E ∈ A.sent d u, A.sender d u E = a := by
  obtain ⟨_,call⟩ := H.call κ
  let t := (A a).thread u
  let data := (A a).cells d u
  let phase := ((T t).seq.atRow i).phase
  have lane : t.2.2.val = u := (A a).lane u (by omega)
  constructor
  · intro ne
    have event := data.published_get i phase d ((A a).active hu) ha call
      (row := x) (p := p) (by rw [lane]; exact count) (by rw [lane]; exact ne)
    obtain ⟨E,⟨h⟩⟩ := ready u (by omega) 2 (by decide) event (k := 0) (l := 0)
      (x := .acc ⟨stateWord t (Scan.offset t ((4*i+d)%3)),
         .rmw (.strong (.relaxed,.relaxed) .gpu)
           (.atom (.alu (.add 32)) [blockCount S.launches[κ].ℓ x d p t.2.2.val a % 2^32] 4)
           (some .ret) data.exchange.old⟩) rfl
    exact ⟨E,mem_sent.mpr ⟨a,ha,_,⟨h⟩⟩,sender_eq ha hu h⟩
  · rintro ⟨E,he,eq⟩
    have issued := sent_at he
    rw [eq] at issued
    obtain ⟨_,_,⟨h⟩⟩ := issued
    have test := (((A a).cells d u).published_only h.hit).2.2.1
    rw [count] at test
    exact (blockCount_publishes call ha).mp test

theorem global_count (ready : ∀ b < 3, (A b).Ready d 3)
    (hd : d < 4) (hu : u < 256)
    (pref : Prefix (vocab S.launches[κ].ℓ) x n d p m)
    (counts : ∀ b < 3, loaded ((A b).cells d u).exchange.bin 0 =
      blockCount S.launches[κ].ℓ x d p u b)
    (ordered : A.Ordered a d u) (load : (A a).Ready d 6) :
    ∃ R z, H.X.rv R = .num (window (vocab S.launches[κ].ℓ) x d p u 1) ∧
      Loaded 4 (H.X.rv R) z ∧ (A a).sums d 0 u = z % 2^32 := by
  obtain ⟨_,call⟩ := H.call κ
  obtain ⟨R,phase,read⟩ := ordered.seed load hu
  have present (b) (hb : b < 3) := positive hb hu (counts b hb) (ready b hb)
  have value := phase.read_global H.ok call pref hd hu (A.sender d u)
    (fun E he => ⟨(sent_at he).1,(present _ (sent_at he).1).mpr ⟨E,he,rfl⟩⟩)
    (fun _ he _ hf => once he hf) (fun b hb => (present b hb).mp)
    (fun E he => by
      have h := (sent_at he).1
      rw [count,counts _ h,Nat.mod_eq_of_lt ((blockCount_le call h).trans_lt (by decide))])
  exact ⟨R,loaded ((A a).cells d u).exchange.source 0,value,
    by rw [read]; exact Val.loads ..,rfl⟩

end Lachesis.TopkMask.Radix.Team
#print axioms Lachesis.TopkMask.Radix.Team.global_count
