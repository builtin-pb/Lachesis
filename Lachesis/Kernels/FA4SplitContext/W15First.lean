import Kernels.FA4SplitContext.W15Slot
import Kernels.FA4SplitContext.W15Path
import Kernels.FA4SplitContext.W15Sites

/-! # Picking the first increment, before knowing the total number

The candidate is addressed by CTA and position in its lane. No prior
increment of that lane can precede the cut at PC 547. This permits a
conditional simulation with a known *first* reply. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec Prepare
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j x b n m : Nat} {v : Val} {y : Entry Location}
  {e : H.E} {xs : List (Entry Location)} {z : State} {r : Record}

def update (c : Call) (p : Launched) (v : Val) : Ev Location :=
  .acc ⟨Tile.words c p.ℓ .counter 0,
    .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩

def First (H : History c S p f a) (t : S.Thread) (i : Nat) : Prop :=
  ∀ d < i, ∀ u w, H.X.ev w ≠ .own t (t,d) 0 (update c p u)

def Answer (H : History c S p f a) (x j : Nat) : Prop :=
  ∀ t : S.Thread, t.1.val = 1 → t.2.1.val = x → t.2.2.val = 480 →
    ∀ i, First H t i → ∀ v e, (H.runs t)[i]? = some ⟨[[update c p v]],[]⟩ →
      H.X.ev e = .own t (t,i) 0 (update c p v) → v = .num j

def Fits (c : Call) (p : Launched) (xs : List (Entry Location)) : Prop :=
  Ordered xs ∧ ∀ y ∈ xs, ∀ m r, y.shape m r → ∀ v, update c p v ∈ r.own.flatten → y.pc = 547

theorem Quiet.not_increment (h : Quiet y) (shape : y.shape m r) :
    update c p v ∉ r.own.flatten := by
  intro hit
  unfold update at hit
  have one := (h _ _ shape _ hit rfl).1
  simpa [Tile.words,arrayBytes] using one

theorem fits (c : Call) (p f : Launched) (t : S.Thread) (b j : Nat) :
    Fits c p (Tile.working c p f t b j) := by
  refine ⟨order ..,?_⟩
  intro y hy m r shape v hit
  cases slot hy with
  | quiet q => exact (q.not_increment shape hit).elim
  | increment eq => subst y; rfl
  | written eq => subst y; obtain rfl := shape; simp [update] at hit
  | full eq => subst y; obtain ⟨_,rfl⟩ := shape; simp [update] at hit
  | empty eq => subst y; obtain ⟨_,rfl⟩ := shape; simp [update] at hit

theorem locate_update (P : Combine.Path H t xs z n)
    (ev : H.X.ev e = .own t (t,i) 0 (update c p v)) (le : i ≤ P.pre.length) :
    ∃ y m r, Marks P i y ∧ y ∈ xs ∧ y.shape m r ∧ update c p v ∈ r.own.flatten := by
  obtain ⟨_,_,eq,hit⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  have mem : update c p v ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  obtain ⟨y,m,mark,hy,shape⟩ := Prepare.mark P hr (by rintro rfl; simp at mem) le
  exact ⟨y,m,r,mark,hy,shape,mem⟩

theorem first (P : Combine.Path H t xs z n)
    (ok : Fits c p xs) (mark : Marks P i (Tile.increment (Tile.words c p.ℓ .counter 0) j)) :
    First H t i := by
  have le : i ≤ P.pre.length := by
    obtain ⟨k,_,⟨lt,rfl⟩|⟨_,rfl⟩⟩ := mark
    · obtain ⟨_,_,small,_⟩ := action P (List.getElem?_eq_getElem lt)
      exact small.le
    exact le_rfl
  intro d lt u w ev
  obtain ⟨y,m,r,g,hy,shape,hit⟩ := locate_update P ev (lt.le.trans le)
  have bad := (positions g mark ok.1).mp lt
  rw [ok.2 y hy m r shape u hit] at bad
  exact (Nat.lt_irrefl _) bad

theorem response (ht : t.1.val = 1) (tid : t.2.2.val = 480) (answer : Answer H t.2.1.val j) :
    Role H t (table c b j (Fits c p)) m (Tile.increment (Tile.words c p.ℓ .counter 0) j) := by
  refine .pinned rfl ?_ ?_
  · rintro _ ⟨_,rfl⟩; simp
  rintro xs z n P ok hx _ hr ⟨v,rfl⟩ vis
  have g : Marks P P.pre.length (Tile.increment (Tile.words c p.ℓ .counter 0) j) :=
    ⟨_,hx,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  have hv := answer t ht rfl tid _ (first P ok g) v e hr ev
  subst v; rfl

variable (F : Frame H) (D : Domains H) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
include F D ht warp

theorem resting (P : Combine.Path H t (Tile.resting c p t) z 164)
    (ended : c.tickets c.batch ≤ t.2.1.val)
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    P.post = [] := by
  refine complete F P ht trivial (idle F D ht) ?_ vis
  intro u hu ux uw
  obtain ⟨z,run⟩ := H.issued.1 u
  have sim := Tile.issued_idle H hu (uw.trans warp) (ux.symm ▸ ended)
  exact ⟨_,_,_,_,⟨[],List.append_nil _⟩,trivial,idle F D hu,segment sim run⟩

theorem active (ev : H.X.ev e = .own t (t,i) 0 (update c p v)) :
    t.2.1.val < c.tickets c.batch := by
  by_contra! ended
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := segment (Tile.issued_idle H ht warp ended) run
  have le : i ≤ P.pre.length := by
    by_contra! lt
    have post := resting F D ht warp P ended (fun _ hr => H.visible_before ev lt hr)
    obtain ⟨_,_,eq,hit⟩ := H.own ev
    cases eq
    obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp hit
    have small := (List.getElem?_eq_some_iff.mp hr).1
    rw [P.steps_eq,post,List.append_nil] at small; omega
  obtain ⟨_,_,_,_,hy,shape,hit⟩ := locate_update P ev le
  exact (quiet_idle hy).not_increment shape hit

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.active
