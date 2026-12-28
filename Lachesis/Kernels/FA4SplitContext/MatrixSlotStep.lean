import Kernels.FA4SplitContext.MatrixSlot

/-! # Every record touching named barrier two has exactly its decoded shape -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location}

def Seen (t : S.Thread) (s : State) (r : Record) : Prop :=
  ∃ w u, (if w = true then syncPC s.pc else retired s.pc) = true ∧
    r = mark (S.prog.env t) s u w

private theorem recognized {w : Bool} {u : Told} {d : Pick}
    (H : History c S p f a) (ht : t.1.val = 1)
    (line : (S.prog.env t).code[s.pc]? = some (none,op w))
    (site : (if w then syncPC s.pc else retired s.pc) = true)
    (h : Instr.step (S.prog.env t) s u d (op w) = some (r,z)) :
    FreeAt 2 r ∨ Seen (S:=S) t s r ∧
      ∀ a : State, a.pc = s.pc → ∃ v b, Valid (S.prog.env t) a v b := by
  rw [perform _ (units H ht).1] at h
  split at h
  · cases h
    refine .inr ⟨⟨w,u,site,rfl⟩,?_⟩
    intro a heq
    unfold Valid
    rw [heq,line]
    exact ⟨_,_,Told.all,Pick.all,perform _ (units H ht).1 _ _ _ _⟩
  cases h
  exact .inl (by simp [FreeAt,decline,meetEv,Ev.fp,History.meet])

theorem validId (H : History c S p f a) (ht : t.1.val = 1)
    (reg : body s.pc) (known : Live.Known syncRegs (t.2.2.val/32) s)
    (hv : Valid (S.prog.env t) s r z) :
    FreeAt 2 r ∨ Seen (S:=S) t s r ∧
      ∀ a : State, a.pc = s.pc → ∃ w b, Valid (S.prog.env t) a w b := by
  obtain ⟨lt,code,_⟩ := decoded_step H ht (.inl hv)
  have small : s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at reg
    omega
  have good := List.all_eq_true.mp slots s.pc (List.mem_range.mpr small)
  generalize lineAt s.pc = line at good code
  obtain ⟨g,op⟩ := line
  have v := hv
  unfold Valid at v
  rw [code] at v
  rcases post_of_step v with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
  · unfold ids at good
    rcases Bool.or_eq_true_iff.mp good with other|bar
    · exact .inl (freeStep 2 H ht hv other h)
    split at bar
    · rename_i heq
      cases heq
      exact recognized (w:=true) H ht code bar h
    · rename_i heq
      cases heq
      exact recognized (w:=false) H ht code bar h
    · rename_i b n form _ _ heq
      cases heq
      have lim := (limits H ht).2
      obtain ⟨kind,vec⟩ := Bool.and_eq_true_iff.mp bar
      have ok := List.all_eq_true.mp vec (t.2.2.val/32) (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true,decide_eq_true_eq] at kind
      cases arg : opd 0 (Live.bank syncRegs s.pc (t.2.2.val/32)) b with
      | none => rw [arg] at ok; contradiction
      | some x =>
        rw [arg] at ok
        change (!Nat.beq x 2 && Nat.blt x 16) = true at ok
        simp only [Bool.and_eq_true,Bool.not_eq_true,Nat.beq_eq,Nat.blt_eq] at ok
        have nz : x ≠ 2 := by rintro rfl; exact Bool.noConfusion ok.1
        exact .inl (otherBar 2 nz ok.2 (known.knows.opd (Tile.text H ht) arg) kind h)
    · contradiction
  · exact .inl (by simp [FreeAt])

theorem step (H : History c S p f a) (ht : t.1.val = 1)
    (reg : body s.pc) (known : Live.Known syncRegs (t.2.2.val/32) s)
    (next : Next (S.prog.env t) s r z) :
    FreeAt 2 r ∨ Seen (S:=S) t s r := by
  rcases next with hv | fails
  · exact (validId H ht reg known hv).imp_right And.left
  cases fails with
  | error => exact .inl (FreeAt.failed (by simp [FreeAt]))
  | @unset _ _ _ _ full _ _ stuck fill hv _ =>
    rcases validId H ht (s:={s with regs:=full}) reg (fun d hd on_ => fill _ _ (known d hd on_)) hv
      with ok | ⟨_,can⟩
    · exact .inl ok.failed
    obtain ⟨w,a,h⟩ := can s rfl
    exact (stuck w a h).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Gate
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.step
