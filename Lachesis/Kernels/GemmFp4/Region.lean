import Kernels.GemmFp4.UnitByte

/-! # Separating the allocation address from the input and output buffers -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

  {l : Loc} {o : Nat}

def Buffer (l : Loc) : Prop :=
  (∃ i j, l = .heap i j) ∨ ∃ u o, l = octet u o ∧ 1024 ≤ o

theorem RangeAt.away {wr : Bool} (ra : RangeAt ℓ t p wr l) : Buffer l := by
  cases ra with
  | input _ _ _ loc =>
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap loc
    exact .inl ⟨_,_,rfl⟩
  | output => exact .inl ⟨_,_,rfl⟩
  | _ => exact .inr ⟨_,_,rfl,by omega⟩

include a h hr hx ad

theorem written_region (soft : Soft l) (wr : X.Writes w) (real : ¬X.IsInit w) (mem : X.In w l) :
    Buffer l ∨ ∃ u o, l = octet u o ∧ 104 ≤ o ∧ o < 108 := by
  obtain ⟨nm,_,_,named,_⟩ := id hx
  cases ev : X.ev w with
  | init => exact (real ⟨_,_,ev⟩).elim
  | unit g b =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ra⟩ := unit_byte a h hr hx ad named ev mem soft
    exact .inl ra.away
  | own t q k x =>
    cases x with
    | acc b =>
      obtain ⟨_,_,_,_,_,_,_,_,site⟩ := direct_call a h hr hx ad named ev soft mem
      have write : b.op.writes := by simpa [Writes,acc?,ev,writes_mapR] using wr
      rw [write] at site
      rcases site with ⟨_,bad,_⟩|⟨o,rfl,⟨lo,hi,_⟩|⟨lo,_⟩⟩
      · cases bad
      · exact .inr ⟨_,_,rfl,lo,hi⟩
      exact .inl (.inr ⟨_,_,rfl,lo⟩)
    | _ => simp [Writes,acc?,ev] at wr

theorem base_safe (lo : 104 ≤ o) (hi : o < 108) : ¬X.RaceAt (octet u o) := by
  rintro ⟨x,y,wr,mem,wx,wy,ax,ay,_,atom,xy,_⟩
  obtain ⟨nm,inj,_,named,_⟩ := id hx
  by_cases put : X.Writes y
  · obtain rfl := base_unique a h hr hx ad named inj lo hi wr wx ax put wy ay
    obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := base_store a h hr hx ad named lo hi wr wx ax
    exact atom (.inl (MorallyStrong.of_acc ev ev (.inl rfl)))
  cases ev : X.ev y with
  | init => exact wy ⟨_,_,ev⟩
  | unit g b =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ra⟩ := unit_byte a h hr hx ad named ev ay (buffer_soft lo)
    rcases ra.away with ⟨_,_,bad⟩ | ⟨_,_,eq,_⟩
    · cases bad
    have := (Loc.byte.inj eq).2.2
    omega
  | own t q k x =>
    cases x with
    | acc b => exact xy (base_read a h hr hx ad lo hi ev put ay wr wx ax)
    | _ => simp [IsMemOp,Reads,Writes,acc?,ev] at mem

theorem bytes_safe (order : ∀ {l}, Buffer l → ¬X.RaceAt l) (soft : Soft l) : ¬X.RaceAt l := by
  intro bad
  obtain ⟨_,_,wr,_,real,_,mem,_⟩ := id bad
  rcases written_region a h hr hx ad soft wr real mem with use|⟨_,_,rfl,lo,hi⟩
  · exact order use bad
  exact base_safe a h hr hx ad lo hi bad

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.bytes_safe
