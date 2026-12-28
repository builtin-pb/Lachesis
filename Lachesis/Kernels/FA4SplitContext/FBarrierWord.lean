import Kernels.FA4SplitContext.FShared

/-! # Initializations, arrivals and parity samples at mailbox addresses -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr pc : Nat} {d k : Src Reg}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht
theorem init_traffic (ha : s.val (S.prog.env t) d = some addr)
    (where_ : outside addr 8 ∨
      addr = 3392 ∧ s.val (S.prog.env t) k = some 1 ∨
      addr = 3400 ∧ s.val (S.prog.env t) k = some 512)
    (h : Instr.step (S.prog.env t) s u v (.mbInit d k) = some (r,z)) :
    Verified t pc r := by
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨fp,hf,n,hn,b,hb,rfl,_⟩ := h
  apply Verified.single
  rcases where_ with away|⟨rfl,one⟩|⟨rfl,many⟩
  · exact .safe (away_bytes H ht (.inl rfl) hf away)
  · cases ((mail H ht).full.symm.trans hf)
    cases (one.symm.trans hn)
    have eq : b = W15.capacity false := Option.some.inj hb.symm
    subst b
    exact .init false
  cases ((mail H ht).empty.symm.trans hf)
  cases (many.symm.trans hn)
  have eq : b = W15.capacity true := Option.some.inj hb.symm
  subst b
  exact .init true

theorem arrive_traffic {sem w i tx}
    (ha : s.val (S.prog.env t) d = some addr)
    (win : w = Win.sp .shared ∨ w = .cluster)
    (where_ : outside addr 8 ∨
      w = .sp .shared ∧ sem = Strength.strong (Rd.relaxed,Wr.release) .cta ∧
      s.val (S.prog.env t) k = some 1 ∧ s.val (S.prog.env t) tx = some 0 ∧
      (addr = 3392 ∧ t.2.2.val/32 = 15 ∨ addr = 3400 ∧ Gives pc))
    (h : Instr.step (S.prog.env t) s u v (.arrive sem w i d k tx) = some (r,z)) :
    Verified t pc r := by
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨fp,hf,n,hn,b,hb,m,hm,rfl,_⟩ := h
  apply Verified.single
  rcases where_ with away|⟨rfl,rfl,one,zero,which⟩
  · exact .safe (away_bytes H ht win hf away)
  cases one.symm.trans hn
  cases zero.symm.trans hm
  have eq : b = W15.capacity false := Option.some.inj hb.symm
  subst b
  rcases which with ⟨rfl,warp⟩|⟨rfl,gives⟩
  · cases (mail H ht).full.symm.trans hf
    exact .publish false (fun _ => warp) nofun
  cases (mail H ht).empty.symm.trans hf
  exact .publish true nofun (fun _ => gives)

end Lachesis.FA4SplitContext.Tile
