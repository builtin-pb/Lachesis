import Kernels.AllReduce.SharedShape
import Kernels.AllReduce.TensorNumbers

/-! # Separation of the three rows

Splitting the shared address at byte, word and thread boundaries recovers
the unique writer, including the case where one copy writes four words. -/

namespace Lachesis.AllReduce
open Front Exec

namespace sharedBytes
variable {κ c o k i : ℕ} {v : String} {l : Option ℕ × Loc}

theorem mapped {S : Launches} {Th Cta : Type} [Inhabited Cta] :
    (sharedBytes κ c v o k).map (ids Th Cta (ℕ × ℕ) (Option ℕ × Loc) S.host).byte =
      sharedBytes κ c v o k := by
  unfold sharedBytes
  rw [List.map_map]
  exact List.map_congr_left fun _ _ => Launches.byte_own (by intros; simp)

theorem get (hi : i < k) :
    (sharedBytes κ c v o k)[i]? = some (some κ,.byte v (some (c,none)) (o+i)) := by
  simp [sharedBytes,List.getElem?_range hi]

theorem mem : l ∈ sharedBytes κ c v o k ↔ ∃ i < k, l = (some κ,.byte v (some (c,none)) (o+i)) := by
  simp [sharedBytes,eq_comm]

end sharedBytes

namespace History.DynamicRows
variable {S : Launches} {C : Calls} {H : History S C}
variable {t u : S.Thread} {a e f i : H.E} {g h d j b : ℕ}
variable {κ : Option ℕ} {p : Option (ℕ × Option ℕ)} {l : Option ℕ × Loc}

def cellByte (t : S.Thread) (g d b : ℕ) : Option ℕ × Loc :=
  (some t.1.val, .byte rowName (some (t.2.1.val,none)) (14336*g+16*t.2.2.val+4*d+b))

structure Cell (l : Option ℕ × Loc) (t : S.Thread) (g d : ℕ) : Prop where
  thread : t.2.2.val < 896
  index : d < 4
  loc : ∃ b < 4, l = cellByte t g d b

theorem Cell.single (x : Cell l t g d) (y : Cell l u h j) : t = u ∧ g = h ∧ d = j := by
  obtain ⟨ht,hd,b,hb,rfl⟩ := x
  obtain ⟨hu,hj,c,hc,eq⟩ := y
  obtain ⟨k,m,n⟩ := t
  obtain ⟨k',m',n'⟩ := u
  simp only [cellByte,Prod.mk.injEq,Option.some.injEq,Loc.byte.injEq,true_and,and_true] at eq
  simp only at ht hu
  obtain rfl := Fin.ext eq.1
  obtain rfl := Fin.ext eq.2.1
  obtain rfl : n=n' := Fin.ext (by omega)
  exact ⟨rfl,by omega,by omega⟩

variable (D : H.DynamicRows)

/-- A word is supplied by one sum store or one lane's copy. -/
def owner (t : S.Thread) (g d : ℕ) (a : H.E) : Prop :=
  (g=0 ∧ D.sum t d a) ∨ ∃ i f, D.copy t g i f a

theorem owner_once (x : D.owner t g d e) (y : D.owner t g d a) : e = a := by
  rcases x with ⟨h,x⟩|⟨i,f,x⟩ <;> rcases y with ⟨k,y⟩|⟨i',f',y⟩
  · exact D.sum_once x y
  · have := (D.copies y).2.1; omega
  · have := (D.copies x).2.1; omega
  · exact D.copy_once x y

theorem load_fp (h : D.load t g d e) : H.X.Reads e ∧ ¬H.X.Writes e ∧
    H.X.fp e = sharedBytes t.1.val t.2.1.val rowName (14336*g+16*t.2.2.val+4*d) 4 := by
  obtain ⟨_,_,_,_,_,_,he⟩ := D.loads h
  exact ⟨by rw [Exec.Reads,acc?,he]; rfl,by simp [Writes,acc?,he,Op.writes],(fp_own he).trans sharedBytes.mapped⟩

theorem load_cell (h : D.load t g d e) (he : H.X.In e l) : Cell l t g d := by
  obtain ⟨hn,_,hd,_⟩ := D.loads h
  rw [In,(D.load_fp h).2.2] at he
  exact ⟨(H.norm_dims t hn).2,hd,sharedBytes.mem.mp he⟩

theorem write_cell (hw : H.X.Writes a) (hi : ¬H.X.IsInit a) (ha : H.X.In a (κ,.byte rowName p b)) :
    ∃ t g d, D.owner t g d a ∧ Cell (κ,.byte rowName p b) t g d := by
  rcases D.writes hw hi ha with ⟨t,d,h⟩|⟨t,g,i,f,h⟩
  · obtain ⟨hn,hd,_,_,_,he⟩ := D.sums h
    rw [In,(fp_own he).trans sharedBytes.mapped] at ha
    refine ⟨t,0,d,.inl ⟨rfl,h⟩,(H.norm_dims t hn).2,hd,?_⟩
    simpa only [cellByte,Nat.mul_zero,Nat.zero_add] using sharedBytes.mem.mp ha
  · obtain ⟨hn,_,_,_,he⟩ := D.copies h
    rw [In,fp_unit he,sharedBytes.mapped] at ha
    obtain ⟨i',hi',eq⟩ := sharedBytes.mem.mp ha
    refine ⟨t,g,i'/4,.inr ⟨_,_,h⟩,(H.norm_dims t hn).2,by omega,i'%4,by omega,?_⟩
    rw [eq,cellByte,Nat.add_assoc _ (4*_),Nat.div_add_mod]

/-- Byte offset of the word within the write supplying it. -/
def part (g d : ℕ) := if g=0 then 0 else 4*d

theorem write_fp (h : D.owner t g d a) (hd : d < 4) :
    H.X.Writes a ∧ ¬H.X.IsInit a ∧ (∃ v, H.X.wv a = .num v) ∧
    ∀ b < 4, (H.X.fp a)[part g d+b]? = some (cellByte t g d b) := by
  rcases h with ⟨rfl,s⟩|⟨i,f,c⟩
  · obtain ⟨_,_,q,k,v,he⟩ := D.sums s
    refine ⟨by rw [Writes,acc?,he]; rfl,not_init_own he,⟨v,by rw [wv,acc?,he]; rfl⟩,?_⟩
    intro b hb
    rw [(fp_own he).trans sharedBytes.mapped]
    simpa only [cellByte,part,↓reduceIte,Nat.mul_zero,Nat.zero_add] using
      (sharedBytes.get (κ:=t.1.val) (c:=t.2.1.val) (v:=rowName) (o:=16*t.2.2.val+4*d) hb)
  · obtain ⟨_,hg,_,hf,he⟩ := D.copies c
    obtain ⟨v,hv,_⟩ := D.tensors.read hf
    refine ⟨by rw [Writes,acc?,he]; rfl,by simp [IsInit,he],
      ⟨v,by rw [wv,acc?,he]; exact hv⟩,?_⟩
    intro b hb
    rw [fp_unit he,sharedBytes.mapped,part,ite_eq_right (by omega : g≠0),cellByte,Nat.add_assoc _ (4*d)]
    exact sharedBytes.get (by omega)

theorem write_mem (h : D.owner t g d a) (c : Cell l t g d) : H.X.In a l := by
  obtain ⟨_,hd,b,hb,rfl⟩ := c
  exact List.mem_of_getElem? ((D.write_fp h hd).2.2.2 b hb)

theorem unique (h : D.owner t g d a) (c : Cell l t g d)
    (hw : H.X.Writes e) (hn : ¬H.X.IsInit e) (he : H.X.In e l) : e = a := by
  obtain ⟨b,hb,rfl⟩ := c.loc
  obtain ⟨u,x,y,o,v⟩ := D.write_cell hw hn he
  obtain ⟨rfl,rfl,rfl⟩ := c.single v
  exact D.owner_once o h

end History.DynamicRows
end Lachesis.AllReduce
