import Kernels.FA4SplitContext.CorrSlot
import Kernels.FA4SplitContext.FBarId

/-! # Every access to barrier one comes from the correction group -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Flow Tile Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record}
  {i k : Nat} {y : Ev Location} {d : H.E}

theorem validOne (H : History c S p f a) (ht : t.1.val = 1)
    (reg : body s.pc) (known : Live.Known syncRegs (t.2.2.val/32) s)
    (hv : Valid (S.prog.env t) s r z) :
    FreeAt 1 r ∨ (3321 ≤ s.pc ∧ s.pc < 5307 ∧ ∃ u, r = mark (S.prog.env t) s u) ∧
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
  · unfold exceptOne at good
    rcases Bool.or_eq_true_iff.mp good with other|bar
    · exact .inl (freeStep 1 H ht hv other h)
    split at bar
    · rename_i heq
      cases heq
      have pc : 3321 ≤ s.pc ∧ s.pc < 5307 := by
        simp only [Bool.or_eq_true,Nat.beq_eq] at bar
        omega
      have full := (units H ht).1
      rw [stepMarker _ full] at h
      split at h
      · cases h
        refine .inr ⟨⟨pc.1,pc.2,_,rfl⟩,?_⟩
        intro a heq
        unfold Valid
        rw [heq,code]
        have h := stepMarker (S.prog.env t) full a Told.all Pick.all
        split at h <;> exact ⟨_,_,Told.all,Pick.all,h⟩
      · cases h
        exact .inl (by simp [FreeAt,decline,meetEv,Ev.fp,History.meet])
    · rename_i b n form _ heq
      cases heq
      have lim := (limits H ht).2
      obtain ⟨kind,vec⟩ := Bool.and_eq_true_iff.mp bar
      have ok := List.all_eq_true.mp vec (t.2.2.val/32) (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true,decide_eq_true_eq] at kind
      cases arg : opd 0 (Live.bank syncRegs s.pc (t.2.2.val/32)) b with
      | none => rw [arg] at ok; contradiction
      | some x =>
        rw [arg] at ok
        change (!Nat.beq x 1 && Nat.blt x 16) = true at ok
        simp only [Bool.and_eq_true,Bool.not_eq_true,Nat.beq_eq,Nat.blt_eq] at ok
        have nz : x ≠ 1 := by rintro rfl; exact Bool.noConfusion ok.1
        exact .inl (otherBar 1 nz ok.2 (known.knows.opd (Tile.text H ht) arg) kind h)
    · contradiction
  · exact .inl (by simp [FreeAt])

theorem isolate (F : Frame H) (ht : t.1.val = 1)
    (ev : H.X.ev d = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) :
    FreeAt 1 r ∨ t.2.2.val/128 = 2 ∧ ∃ s u, r = mark (S.prog.env t) s u := by
  by_cases use : Seed.Quiet r
  · refine .inl ⟨?_,by simp [use.1]⟩
    intro st hst x hx κ b mem
    rcases use.2 st hst x hx _ mem with ⟨_,_,he⟩|⟨_,_,_,_,he⟩ <;> cases he
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr use
  have ⟨known,reg⟩ := syncAlong ht (syncSeed pc kn) (by rw [pc]; rfl) run
  rcases next with hv | fails
  · rcases validOne H ht reg known hv with quiet|⟨⟨lo,hi,ok⟩,_⟩
    · exact .inl quiet
    exact .inr ⟨atCorrection ht run pc kn lo hi,s,ok⟩
  cases fails with
  | error => exact .inl (by simp [FreeAt,StepOut.fail,Ev.fp])
  | @unset _ _ _ _ full _ _ stuck fill hv _ =>
    rcases validOne H ht (s:={s with regs:=full}) reg (fun d hd on_ => fill _ _ (known d hd on_)) hv with ok | ⟨_,can⟩
    · exact .inl ok.failed
    obtain ⟨w,a,h⟩ := can s rfl
    exact (stuck w a h).elim

end Lachesis.FA4SplitContext.Corr.Fix.Transpose

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.isolate
