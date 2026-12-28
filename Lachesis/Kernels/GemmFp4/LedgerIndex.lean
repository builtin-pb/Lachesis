import Kernels.GemmFp4.Present

/-! # The index of an arrival, in both directions -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 30000
set_option maxHeartbeats 2800000
variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

def single : List Nat := [232,244,253,266,278,288,602,616,631]

theorem chose {c : Slot} (hc : c ∈ tape t win) (op : c.op.isSome) (line : c.spot.pc ∈ single) : win = true := by
  have made : Made t win c.spot := ⟨c,hc,op,rfl⟩
  simp only [single,List.mem_cons,List.not_mem_nil,or_false] at line
  by_contra no
  rcases line with line | line | line | line | line | line | line | line | line <;> (locate made line with w; simp_all)

theorem due_line {u g : Nat} {s : Seat} (hs : s ∈ due (.full u g)) : s.2 ∈ single :=
  (by decide : ∀ r < 2, ∀ s ∈ due (.full r 0), s.2 ∈ single) _ (Nat.mod_lt _ (by decide)) s (due_rank u g ▸ hs)

/-- A payment names its thread, place and event. -/
theorem Pays.one {w : Word} {n : Nat} {s : Seat} {t t' : Thread ℓ} {p p' : Spot} {r r' : Ref} (hs : s ∈ due w) (a : Pays ℓ w n s t p r)
    (b : Pays ℓ w n s t' p' r') : p = p' ∧ r = r' ∧ t.1.val = t'.1.val ∧ t.2.val / 32 = t'.2.val / 32 ∧ (p.pc ∈ single ∨ t = t') := by
  have cta {t : Thread ℓ} : t.1.val = 2 * pair t + rank t := by unfold pair rank; omega
  have warp {t : Thread ℓ} {k : Nat} (h : kind t = k) (big : k = 4 ∨ k = 5) : t.2.val / 32 = k := by
    unfold kind at h; split_ifs at h <;> omega
  have thread (p' : pair t = pair t') (r' : rank t = rank t') (l : t.2.val = t'.2.val) : t = t' := Prod.ext (Fin.ext (by rw [cta,cta,p',r'])) (Fin.ext l)
  cases w with
  | full u g =>
    obtain ⟨a1,a2,a3,rfl,rfl⟩ := a; obtain ⟨b1,b2,b3,rfl,rfl⟩ := b
    have big : (if s.2 = 616 then 4 else 5) = 4 ∨ (if s.2 = 616 then 4 else 5) = 5 := by split <;> simp
    exact ⟨rfl,rfl,by rw [cta,cta]; omega,by rw [warp a1 big,warp b1 big],.inl (due_line hs)⟩
  | empty | accFull =>
    obtain ⟨a1,a2,a3,rfl,rfl⟩ := a; obtain ⟨b1,b2,b3,rfl,rfl⟩ := b
    exact ⟨rfl,rfl,by rw [cta,cta]; omega,by rw [warp a1 (by simp),warp b1 (by simp)],.inl (by simp [inStep,closing,single])⟩
  | accEmpty z =>
    obtain ⟨a1,a2,a3,rfl,rfl⟩ := a; obtain ⟨b1,b2,b3,rfl,rfl⟩ := b
    obtain rfl := thread (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm)
    exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩
  | paired u =>
    obtain ⟨_,a2,a3,a4,rfl,rfl⟩ := a; obtain ⟨_,b2,b3,b4,rfl,rfl⟩ := b
    obtain rfl := thread (a2.trans b2.symm) (a3.trans b3.symm) (a4.trans b4.symm)
    exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩


variable {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc} {w : Word} {m n j k : Nat} {e b : E}

theorem ledger_bounds (ar : (ledger stop X name).arr w n j e) : j < w.mode.slots := by
  obtain ⟨_,s,due,rfl,_⟩ := ar
  exact Word.position_lt due

theorem ledger_unique (inj : Function.Injective name)
    (ar : (ledger stop X name).arr w n j e) (ar' : (ledger stop X name).arr w n j b) : e = b := by
  obtain ⟨_,s,due,rfl,t,i,c,r,_,row,op,pay,key⟩ := ar
  obtain ⟨_,s',due',pos,u,i',d,r',_,row',op',pay',key'⟩ := ar'
  obtain rfl := Word.position_inj due' due pos
  obtain ⟨spot,rfl,ct,wp,alt⟩ := pay.one due pay'
  have same : t = u := by
    rcases alt with line | eq
    · have a := chose (List.mem_of_getElem? row) op line
      have a' := chose (List.mem_of_getElem? row') op' (spot ▸ line)
      rw [wins,decide_eq_true_eq,elected,ct,wp] at a
      rw [wins,decide_eq_true_eq,elected] at a'
      exact Prod.ext (Fin.ext ct) (Fin.ext (by omega))
    exact eq
  subst u
  obtain rfl := (sorted_index (tape_sorted t _) row row').2.mp spot
  exact inj (key.trans key'.symm)

theorem ledger_seat (ar : (ledger stop X name).arr w n j e)
    (ar' : (ledger stop X name).arr w m k e) : n = m ∧ j = k := by
  obtain ⟨real,s,due,rfl,t,i,c,r,_,row,_,pay,key⟩ := ar
  obtain ⟨_,s',due',rfl,u,i',d,r',_,row',_,pay',key'⟩ := ar'
  have eq := key.symm.trans key'
  have same : t = u ∧ i = i' ∧ r = r' := by
    cases r <;> cases r' <;> simp only [Ref.name] at eq <;> cases eq <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨rfl,rfl,rfl⟩ := same
  obtain rfl := Option.some.inj (row.symm.trans row')
  obtain ⟨_,rfl,rfl⟩ := pay.label real real due due' pay'
  exact ⟨rfl,rfl⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.ledger_unique
