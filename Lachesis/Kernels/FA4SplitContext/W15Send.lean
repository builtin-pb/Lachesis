import Kernels.FA4SplitContext.W15First

/-! # The suffix scan, election and publication

Under a prediction only for the *first* atomic operation, a visible
disagreement must be the load of the third word at PC 736. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j x b n m pc : Nat} {z : State}
  {K : Table} {fp : List Location}

def out (x n : Nat) := [read 736 (Tile.shared x 2392 4) n,Tile.release 739 (Tile.shared x 2376 8),
  Tile.observe 742 (Tile.shared x 2376 8) false,Tile.leave]

def parcel (t : S.Thread) (f : Launched) (n : Nat) :=
  let e := S.prog.env t
  let B := Tile.shared t.2.1.val
  let winner := Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)
  Tile.observe 727 (B 2376 8) true :: exchange e 728 (fun _ => 0) ::
    ((if winner = e.lane then [Tile.written B n,Tile.release 733 (B 2368 8)] else []) ++
      [Tile.observe 735 (B 2368 8) false])

noncomputable def front (c : Call) (p f : Launched) (t : S.Thread) (b j : Nat) :=
  (Tile.opening c t ++ Tile.initScan (S.prog.env t) c (Tile.words c p.ℓ) (Tile.params t)) ++
    (Tile.choices (S.prog.env t) c (Tile.params t) b ++
      (Tile.responses (S.prog.env t) c (Tile.words c p.ℓ) (Tile.params t) b j ++ parcel t f c.batch))

theorem separate :
    Tile.working c p f t b j = front c p f t b j ++ out t.2.1.val c.batch := by
  simp only [Tile.working,Tile.visits,Tile.send,Tile.back,front,out,parcel,
    List.append_assoc,List.cons_append,List.nil_append]

theorem Script.arrive {es : List (Entry Location)}
    (rest : Script H t K n m es) : Script H t K n m (Tile.release pc fp :: es) := by
  refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ => trivial)) rest
  rintro _ ⟨_,rfl⟩
  simp

theorem publish (site : K.site m = 728) (arg : K.value m = fun _ => 0) :
    Script H t K (m+1) m (parcel t f n) := by
  refine .observe (.step (.shfl site arg) ?_)
  split
  · refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ => trivial)) (.arrive (.observe .nil))
    rintro _ rfl
    simp
  exact .observe .nil

def next (b : Nat) := 16+(if b=0 then 0 else 1)

variable (F : Frame H) (D : Domains H) (ht : t.1.val = 1)
include F D ht

set_option maxHeartbeats 1400000 in
theorem suffix :
    Script H t (table c b j (Fits c p)) (next b+8) (next b)
      (Tile.finishScan (S.prog.env t) c (Tile.words c p.ℓ) (Tile.params t) b j) := by
  cases b <;> refine .step (.shfl rfl rfl) ?_
  all_goals
    refine (scans F D ht (m:=next _ + 1) .suffix ?_ ?_).append ?_
    all_goals try rfl
    refine Script.append (n:=next _ + 8) ?_ (.load (fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) .nil)
    exact .step (.shfl rfl rfl) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl)
      (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil)))))

variable (warp : t.2.2.val/32 = 15)
include warp

theorem send (answer : Answer H t.2.1.val j) :
    Script H t (table c b j (Fits c p)) (next b+8+1) 0 (front c p f t b j) := by
  refine (initial F D ht).append ((choice ht).append ?_)
  refine Script.append (n:=next b+8) ?_ ?_
  · unfold Tile.responses
    refine Script.append (n:=next b) ?_ (suffix F D ht)
    by_cases zero : (S.prog.env t).lane.val = 0
    · rw [if_pos zero]
      rw [Tile.lane] at zero
      exact .step (response ht (by omega) answer) .nil
    rw [if_neg zero]
    exact .nil
  cases b <;> exact publish rfl rfl

variable (P : Combine.Path H t (Tile.working c p f t b j) z 295)
  (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1))
  (hj : j < c.tickets c.batch) (answer : Answer H t.2.1.val j)
include hb lo hi hj answer

theorem reached (post : P.post ≠ [])
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    (front c p f t b j).length ≤ P.done.length := by
  refine past F P ht (fits ..) ⟨_,separate.symm⟩ (send F D ht warp answer) ?_ post vis
  intro u hu ux uw
  obtain ⟨z,run⟩ := H.issued.1 u
  have sim := Tile.issued_live H hu (uw.trans warp) hb (ux.symm ▸ lo) (ux.symm ▸ hi) hj
  exact ⟨_,_,_,_,⟨_,separate.symm⟩,fits ..,send F D hu (uw.trans warp) (ux.symm ▸ answer),
    segment sim run⟩

theorem delayed (post : P.post ≠ [])
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    Marks P P.pre.length (read 736 (Tile.shared t.2.1.val 2392 4) c.batch) ∧
    ∃ v : Val, ∃ e, H.X.ev e = .own t (t,P.pre.length) 0
      (.acc ⟨Tile.shared t.2.1.val 2392 4,.read .weak .ret v⟩) ∧ v ≠ .num c.batch := by
  have len := reached F D ht warp P hb lo hi hj answer post vis
  obtain ⟨y,r,hx,hr,shape,bad⟩ := P.cut post
  have mem := hx
  simp only [separate,List.getElem?_append_right len] at mem
  have take := List.mem_of_getElem? mem
  simp only [out,List.mem_cons,List.not_mem_nil,or_false] at take
  rcases take with rfl|rfl|rfl|rfl <;> try exact (bad trivial).elim
  refine ⟨⟨_,hx,.inr ⟨rfl,rfl⟩⟩,?_⟩
  obtain ⟨v,rfl⟩ := shape
  obtain ⟨e,ev⟩ := vis _ hr (k:=0) (j:=0) rfl
  exact ⟨v,e,ev,by rintro rfl; exact bad rfl⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.delayed
