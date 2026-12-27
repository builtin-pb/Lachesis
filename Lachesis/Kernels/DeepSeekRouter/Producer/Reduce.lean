import Kernels.DeepSeekRouter.Producer.Collective
import Kernels.DeepSeekRouter.Producer.Selection

/-! # One packed maximum, two warp reductions

Record the actual upper and lower offers in the two records. Joining
the returned tables will give a Key.Offered witness for each lane. -/

namespace Lachesis.Router.Producer
open Front Flow

theorem Key.parts_pack {x l : Nat} (hx : x < 2^32) (hl : l < 2^32) :
    pack x l < 2^64 ∧ x = pack x l / 2^32 ∧ l = pack x l % 2^32 := by
  rw [pack_eq]; omega

theorem Key.parts_split {z : Nat} (hz : z < 2^64) :
    z < 2^64 ∧ bits z 32 32 = z / 2^32 ∧ AluOp.apply (.cvt 32 64 false) [z] = z%2^32 :=
  ⟨hz,Key.high hz,Key.low _⟩

theorem eq_signed {x y w : Nat} (hw : w = 32 ∨ w = 64) :
    AluOp.apply (.setp .eq w true) [x,y] = AluOp.apply (.setp .eq w false) [x,y] := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,↓reduceIte,beq_iff_eq,
    Int.ofNat_inj,toInt]
  rcases hw with rfl|rfl <;> split_ifs <;> omega

private theorem max_bound (xs : List Nat) (z : Nat) (hz : z < 2^32) :
    xs.foldl (fun a y => AluOp.apply (.max 32 false) [a,y]) z < 2^32 := by
  induction xs generalizing z with
  | nil => exact hz
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    change (if Cmp.gt.on 32 false y z then y % 2^32 else z % 2^32) < 2^32
    split <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Both replies of a single lane at a pair of reduction sites. -/
structure Pair where
  hi : Told
  lo : Told

def Pair.tables (r : Pair) : Offers × Offers := (r.hi.ins,r.lo.ins)
def Pair.upper (r : Pair) : Nat := reduxOf (.max 32 false) 0 r.hi.ins
def Pair.lower (r : Pair) : Nat := reduxOf (.max 32 false) 0 r.lo.ins
def Pair.winner (r : Pair) := Key.winner r.tables
def Pair.value (r : Pair) := Key.index r.winner
def Pair.lowOffer (r : Pair) (z : Nat) := if z/2^32 = r.upper then z%2^32 else 0

theorem Pair.upper_lt (r : Pair) : r.upper < 2^32 := max_bound _ _ (Nat.two_pow_pos _)
theorem Pair.lower_lt (r : Pair) : r.lower < 2^32 := max_bound _ _ (Nat.two_pow_pos _)

variable {g : Gate} {S : Launches} {t : S.Thread} {T : LaneTrack (S := S) t}
    {i j pc m x l z a b d₁ p k d₂ : Nat} {bs : Regs} {rs : Acts}

def Pair.events (r : Pair) (g : Gate) (t : S.Thread) (j m pc z : Nat) : Acts :=
  [(j,warp (S:=S) g t m pc (z / 2^32) r.hi),
   (j+3,warp (S:=S) g t (m+1) (pc+3) (r.lowOffer z) r.lo)]

theorem Pair.offered (r : Pair) {q : Fin 32} {h l : Offers}
    (hi : h = r.hi.ins) (lo : l = r.lo.ins)
    (hh : h q = some ⟨pos g pc,z / 2^32⟩)
    (hl : l q = some ⟨pos g (pc+3),r.lowOffer z⟩) :
    Key.Offered h l q z := by
  subst h l
  exact ⟨_,_,hh,hl,rfl,rfl⟩

set_option maxHeartbeats 700000 in
theorem W.reduce (h : W T g i j pc m bs rs)
    (high : fp32.line pc = (none,.redux (.max 32 false) 0 d₁ (.reg a) (.imm full)))
    (test : fp32.line (pc+1) = (none,.alu (.setp .eq 32 true) p [.reg d₁,.reg a]))
    (mask : fp32.line (pc+2) = (none,.alu .selp k [.reg b,.imm 0,.reg p]))
    (low : fp32.line (pc+3) = (none,.redux (.max 32 false) 0 d₂ (.reg k) (.imm full)))
    (sh : Site pc fun f => (none,.redux (.max 32 false) 0 (reg f d₁) (.reg (reg f a)) (.imm full)))
    (st : Site (pc+1) fun f => (none,.alu (.setp .eq 32 true) (reg f p) [.reg (reg f d₁),.reg (reg f a)]))
    (sm : Site (pc+2) fun f => (none,.alu .selp (reg f k) [.reg (reg f b),.imm 0,.reg (reg f p)]))
    (sl : Site (pc+3) fun f => (none,.redux (.max 32 false) 0 (reg f d₂) (.reg (reg f k)) (.imm full)))
    (free : d₁ ≠ a ∧ d₁ ≠ b ∧ p ≠ b)
    (ha : bs.lookup a = some x) (hb : bs.lookup b = some l)
    (parts : z < 2^64 ∧ x = z / 2^32 ∧ l = z%2^32) :
    ∃ r : Pair, let cmp := AluOp.apply (.setp .eq 32 false) [r.upper,x]
      W T g i (j+4) (pc+4) (m+2)
        ((d₂,r.lower)::(k,AluOp.apply .selp [l,0,cmp])::(p,cmp)::(d₁,r.upper)::bs)
        (rs ++ r.events (S:=S) g t j m pc z) := by
  have hx : x < 2^32 := by omega
  have hl : l < 2^32 := by omega
  obtain ⟨u,h⟩ := h.redux high sh ha
  let v := reduxOf (.max 32 false) 0 u.ins
  let cmp := AluOp.apply (.setp .eq 32 false) [v,x]
  let n := AluOp.apply .selp [l,0,cmp]
  have hv : v < 2^32 := max_bound _ _ (Nat.two_pow_pos _)
  obtain ⟨hda,hdb,hpb⟩ := free
  have h := h.alu test st (ns := [v,x]) (by
    simp [vals,opd,List.lookup_cons,ha,show (a == d₁) = false by simpa using Ne.symm hda,v]) rfl rfl
  have h := h.pin (w:=cmp) (eq_signed (.inl rfl))
  have h := h.alu mask sm (ns := [l,0,cmp]) (by
    simp [vals,opd,List.lookup_cons,hb,show (b == p) = false by simpa using Ne.symm hpb,
      show (b == d₁) = false by simpa using Ne.symm hdb,cmp,v]) rfl rfl
  obtain ⟨u',h⟩ := h.redux (v:=n) low sl (by simp [opd,n])
  let r : Pair := ⟨u,u'⟩
  have hn : n = r.lowOffer z := by
    rw [show n = if x = v then l else 0 from Key.keep hv hx l,parts.2.1,parts.2.2]; rfl
  have hn' : n < 2^32 := by rw [hn]; unfold Pair.lowOffer; split <;> omega
  have hh : x % 2^32 = z/2^32 := (Nat.mod_eq_of_lt hx).trans parts.2.1
  rw [hh,Nat.mod_eq_of_lt hn',List.append_assoc] at h
  refine ⟨r,?_⟩
  unfold Pair.events
  rw [← hn]
  exact h

/-- One lane's contribution to a chain of collective selections. -/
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

end Lachesis.Router.Producer
