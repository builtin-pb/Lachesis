import Proofs.Router.Collective
import Proofs.Router.Selection

/-!
# Two successive warp reductions select a packed key

The same four instructions occur in all fourteen selections. Every lane
first offers a high word, then its low word or zero. At the second wait
each supplying lane certifies both offers. A returned wait therefore
suffices for a range proof, even in a disputed prefix.
-/

namespace Lachesis.Router

open Front Flow

theorem Key.parts_pack {x l : Nat} (hx : x < 2^32) (hl : l < 2^32) :
    pack x l < 2^64 ∧ x = pack x l / 2^32 ∧ l = pack x l % 2^32 := by
  rw [pack_eq]; omega

theorem Key.parts_split {z : Nat} (hz : z < 2^64) :
    z < 2^64 ∧ bits z 32 32 = z / 2^32 ∧ AluOp.apply (.cvt 32 64 false) [z] = z%2^32 :=
  ⟨hz,Key.high hz,Key.low _⟩

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {pc m k δ x l z a b d₁ p t d₂ : Nat} {bs : Regs}

/-- The pair of warp instances beginning at meeting number m. -/
def pair (u : Nat → Offers) (m : Nat) := (u m,u (m+1))

theorem Point.reduce (h : Point y pc m k δ bs)
    (high : instruction pc = (none,.redux (.max 32 false) 0 d₁ (.reg a) (.imm full)))
    (test : instruction (pc+1) = (none,.alu (.setp .eq 32 false) p [.reg d₁,.reg a]))
    (mask : instruction (pc+2) = (none,.alu .selp t [.reg b,.imm 0,.reg p]))
    (low : instruction (pc+3) = (none,.redux (.max 32 false) 0 d₂ (.reg t) (.imm full)))
    (free : d₁ ≠ a ∧ d₁ ≠ b ∧ p ≠ b)
    (ha : bs.lookup a = some x) (hb : bs.lookup b = some l)
    (parts : z < 2^64 ∧ x = z / 2^32 ∧ l = z%2^32)
    (site : pc = meetingPc m ∧ pc+3 = meetingPc (m+1))
    (kind : m%2 = 1 ∧ (m < 4 ∨ 7 ≤ m))
    (lim : m+1 < rounds y.t.2.val)
    (len : pc+3 < 692 ∧ pc+3+δ ≤ 800)
    (group : groupLow (m+1) → Key.Group y.env.lane z)
    (expert : expertLow (m+1) → Key.Good 287 z) :
    let u := reduxOf (.max 32 false) 0 (y.u m)
    let v := reduxOf (.max 32 false) 0 (y.u (m+1))
    let cmp := AluOp.apply (.setp .eq 32 false) [u,x]
    Key.Offered (y.u m) (y.u (m+1)) y.env.lane z ∧ Gathered y.u (y.t.2.val/32) (m+1) ∧
    Point y (pc+4) (m+2) k δ ((d₂,v)::(t,AluOp.apply .selp [l,0,cmp])::(p,cmp)::(d₁,u)::bs) := by
  have hx : x < 2^32 := by omega
  have hl : l < 2^32 := by omega
  obtain ⟨ho,hg,h⟩ := h.redux high (x := x) ha (by omega) (by omega) (by omega) (by omega)
    (fun _ => by
      refine ⟨site.1,Nat.mod_lt _ (Nat.two_pow_pos _),by omega,by omega,by omega,?_,?_⟩
      · unfold groupLow; omega
      · unfold expertLow; omega)
  rw [Nat.mod_eq_of_lt hx] at ho
  let u := reduxOf (.max 32 false) 0 (y.u m)
  let cmp := AluOp.apply (.setp .eq 32 false) [u,x]
  let n := AluOp.apply .selp [l,0,cmp]
  obtain ⟨hda,hdb,hpb⟩ := free
  have h := h.compute test (ns := [u,x]) (by
    simp [List.mapM_cons,operand,TState.val,List.lookup_cons,ha,show (a == d₁) = false by simpa using Ne.symm hda,u]) rfl rfl
    (by omega) (by omega)
  have h := h.compute mask (ns := [l,0,cmp]) (by
    simp [List.mapM_cons,operand,TState.val,List.lookup_cons,hb,show (b == p) = false by simpa using Ne.symm hpb,
      show (b == d₁) = false by simpa using Ne.symm hdb,cmp,u])
    rfl rfl (by omega) (by omega)
  have hn : n = if x = u then l else 0 := Key.keep hg.max_lt hx l
  have hn' : n < 2^32 := by rw [hn]; split <;> omega
  have offered (he : y.u (m+1) y.env.lane = some ⟨pc+3,n%2^32⟩) :
      Key.Offered (y.u m) (y.u (m+1)) y.env.lane z := by
    refine ⟨_,_,ho,he,parts.2.1,?_⟩
    change n % 2^32 = if x = u then z%2^32 else 0
    rw [Nat.mod_eq_of_lt hn',hn,parts.2.2]
  obtain ⟨ho',hg',h⟩ := h.redux low (x := n) (by simp [operand,TState.val,n]) len.1 len.2 lim (by omega)
    (fun he => ⟨site.2,Nat.mod_lt _ (Nat.two_pow_pos _),by omega,by omega,by omega,
      fun hg => ⟨z,group hg,offered he⟩,fun hx => ⟨z,expert hx,offered he⟩⟩)
  exact ⟨offered ho',hg',h⟩

/-- A lane's contribution to a list of selections. -/
def LaneRounds (q : Fin 32) (pad : Nat) : List Nat → List (Offers × Offers) → Prop
  | _, [] => True
  | xs, r :: rs => Key.Offered r.1 r.2 q (xs.headD 0) ∧
      LaneRounds q pad (Key.shift (Key.winner r) pad xs) rs

theorem all_rounds {pad : Fin 32 → Nat} {xs : Fin 32 → List Nat} {rs : List (Offers × Offers)}
    (h : ∀ q, LaneRounds q (pad q) (xs q) rs) : Key.Rounds pad xs rs := by
  induction rs generalizing xs with
  | nil => trivial
  | cons r rs ih =>
    exact ⟨fun q => (h q).1,ih (xs := fun q => Key.shift (Key.winner r) (pad q) (xs q))
      (fun q => (h q).2)⟩

#print axioms Point.reduce
end Lachesis.Router
