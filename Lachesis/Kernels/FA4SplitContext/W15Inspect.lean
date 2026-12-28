import Kernels.FA4SplitContext.W15Need
import Kernels.FA4SplitContext.W15Neutral
import Kernels.FA4SplitContext.CorrZone

/-! # A path to one observed record, with witnesses for its earlier records -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j n h pc k m : Nat} {s z : State} {r : Record}
  {b b' : Regs} {ds : List Nat}

inductive Path (H : History c S p f a) (t : S.Thread) (i : Nat) (r : Record) :
    Nat → State → Nat → Prop where
  | here {s z : State} : Defined s → Next (S.prog.env t) s r z → Path H t i r i s 0
  | more {j : Nat} {s y : State} {m : Nat} {u : Record} : Defined s → Next (S.prog.env t) s u y → (H.runs t)[j]? = some u →
      H.Visible t j u → Path H t i r (j+1) y m → Path H t i r j s (m+1)

theorem Path.live (p : Path H t i r j s m) : Defined s := by
  cases p with
  | here h | more h => exact h

private theorem from_issues {s : State} {j : Nat} (ht : t.1.val = 1) (bound : Tile.body s.pc) (live : Defined s) {ev : Ev Location} {e : H.E}
    (vis : H.X.ev e = .own t (t,i) k ev) (hr : (H.runs t)[i]? = some r)
    (run : Issues (S.prog.env t) s ((H.runs t).drop j) z)
    (le : j ≤ i) : Path H t i r j s (i-j) := by
  have len := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  rw [List.drop_eq_getElem_cons len] at run
  obtain ⟨y,next,rest⟩ := run
  rcases le.eq_or_lt with rfl|lt
  · rw [Nat.sub_self]
    cases Option.some.inj ((List.getElem?_eq_getElem len).symm.trans hr)
    exact .here live next
  rw [show i-j=i-(j+1)+1 by omega]
  exact .more live next (List.getElem?_eq_getElem len)
    (H.visible_before vis lt (List.getElem?_eq_getElem len))
    (from_issues ht (Tile.inside H ht next bound) (advance H ht live next bound) vis hr rest lt)
termination_by i-j

def Elected (H : History c S p f a) (t : S.Thread) :=
  Fin.ofNat 32 (f.ℓ.leader t.2.1.val 15 full) = (S.prog.env t).lane

inductive Legal (H : History c S p f a) (t : S.Thread) (i : Nat) (r : Record) : Prop where
  | other : Silent r → Legal H t i r
  | take {n : Nat} : Ready H t i n 0 →
      (Tile.observe 727 (Tile.shared t.2.1.val 2376 8) (n%2 == 0)).shape 0 r → Legal H t i r
  | store {n : Nat} {d : Packet} : Ready H t i n 1 → Elected H t →
      Packet.Valid d c → r = d.stores t.2.1.val → Legal H t i r
  | tell {n : Nat} : Ready H t i n 2 → Elected H t →
      (Tile.release 733 (Tile.shared t.2.1.val 2368 8)).shape 0 r → Legal H t i r
  | hear {n : Nat} : Ready H t i n 3 →
      (Tile.observe 735 (Tile.shared t.2.1.val 2368 8) ((n+1)%2 == 0)).shape 0 r → Legal H t i r
  | give {n : Nat} : Ready H t i n 5 →
      (Tile.release 739 (Tile.shared t.2.1.val 2376 8)).shape 0 r → Legal H t i r

def Proof (H : History c S p f a) (t : S.Thread) (n h m pc : Nat) (b : Regs) : Prop :=
  ∀ ⦃s : State⦄, s.pc = pc → Knows s b → ∀ ⦃j⦄, Ready H t j n h →
    ∀ ⦃i r k⦄, k ≤ m → Path H t i r j s k → Legal H t i r

theorem select (h' : Keeps b b') (next : Proof H t n h m pc b') : Proof H t n h m pc b :=
  fun _ eq kn => next eq (fun _ _ hv => kn (h'.lookup hv))

theorem less {l : Nat} (le : l ≤ m) (next : Proof H t n h m pc b) : Proof H t n h l pc b :=
  fun _ eq kn _ ok _ _ _ l' => next eq kn ok (l'.trans le)

theorem inspect (F : Frame H) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
    (check : ∀ m, Proof H t 0 0 m 31 [(43,15),(37,1024)])
    {e : H.E} {ev : Ev Location} (vis : H.X.ev e = .own t (t,i) k ev)
    (hr : (H.runs t)[i]? = some r) (use : ¬ Tile.Seed.Quiet r) : Legal H t i r := by
  obtain ⟨s,z,state,le,run⟩ := Tile.Seed.boot F ht vis (by
    intro w hw
    cases Option.some.inj (hr.symm.trans hw)
    exact use)
  rw [warp] at state
  refine check _ state.pc (fun _ _ hx => state.kn (Keeps.lookup ?_ hx)) (start ..) le_rfl
    (from_issues ht (by rw [state.pc]; rfl) ?_ vis hr run le)
  · exact ⟨rfl,rfl,trivial⟩
  intro d hd
  rw [state.pc] at hd
  change d ∈ [1,2,3,33,34,35] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,state.kn rfl⟩

theorem pick {x : Nat} (slot : x ∈ need pc) (next : ∀ w, Proof H t n h m pc ((x,w)::b)) :
    Proof H t n h m pc b := by
  intro s eq kn l Q i r k le path
  obtain ⟨w,hw⟩ := path.live x (by rwa [eq])
  refine next w eq ?_ Q le path
  intro d y hy
  rw [List.lookup_cons] at hy
  split at hy
  · rename_i he
    cases hy
    rwa [beq_iff_eq.mp he]
  exact kn hy

theorem end_code (ht : t.1.val = 1) (eq : s.pc = 5311)
    (path : Path H t i r j s m) : False := by
  have len : (S.prog.env t).code.length = 5311 := by
    rw [(Tile.code H ht).1,forward.body]; simp
  have none := List.getElem?_eq_none (len.trans eq.symm).le
  cases path with
  | here _ h | more _ h =>
    rcases h with h|h
    · simp [Valid,none] at h
    cases h with
    | error _ line | unset line => rw [none] at line; contradiction

theorem silent_step (Q : Ready H t j n h) (hr : (H.runs t)[j]? = some r) (clear : Silent r) :
    Ready H t (j+1) n h :=
  Q.skip ((phase Q.start hr).trans clear.tag)

end Lachesis.FA4SplitContext.W15.Check
