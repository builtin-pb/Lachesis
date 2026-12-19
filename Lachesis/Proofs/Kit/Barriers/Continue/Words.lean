import Proofs.Kit.Barriers.Continue.Demand

/-! # Next steps on shared signals and CTA collectives -/

namespace Lachesis.Flow.Barriers.Footprints
open Front Warp Operands

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {x : Var} {s : State} {a b : Src Nat} {m n : Nat} {z : Nat} {vs : List Nat}

private theorem address (f : Holds x d ℓ) {k} (ok : fits x n k) :
    let e := (ℓ.prog d).env t
    (e.locate (.sp .shared) 1 n).isSome ∧ e.mapa n 0 = some n := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨pos,lo⟩,hi⟩,top⟩,_⟩,_⟩ := ok
  have good : n < PTX.ctaSharedWindow := by omega
  constructor
  · change ((ℓ.env d t.1 t.2).locate _ _ _).isSome
    rw [locate f (.inl rfl) lo (by omega) good (Nat.mod_one _) (Nat.mod_one _)]
    rfl
  change (ℓ.env d t.1 t.2).mapa n 0 = some n
  rw [KLaunch.mapa_one f.1]
  simp [mapaOf,Nat.div_eq_of_lt good,Nat.mod_eq_of_lt good]

theorem request (f : Holds x d ℓ)
    (ha : s.val ((ℓ.prog d).env t) a = some n) (hb : s.val ((ℓ.prog d).env t) b = some m)
    (ok : fits x n 16 && fits x m 8) : Can ((ℓ.prog d).env t) s (.tryCancel a b true) := by
  let e := (ℓ.prog d).env t
  obtain ⟨hn,hm⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨la,xa⟩ := address (t := t) f hn
  obtain ⟨lb,xb⟩ := address (t := t) f hm
  obtain ⟨_,out⟩ := Option.isSome_iff_exists.mp (bytes (c := t.1) (t := t.2) f (.inr rfl) hn)
  obtain ⟨_,word⟩ := Option.isSome_iff_exists.mp (bytes (c := t.1) (t := t.2) f (.inr rfl) hm)
  have hd : e.dests (.sp .shared) (some e.everyCta) =
      [(.cluster,fun p => do guard (e.locate (.sp .shared) 1 p).isSome; e.mapa p 0)] := by
    rw [show e.everyCta = 1 from KLaunch.everyCta_one f.1 d t.1 t.2]; rfl
  change e.bytes .cluster 16 16 n = _ at out
  change e.bytes .cluster 8 8 m = _ at word
  change s.val e _ = _ at ha hb
  change (e.locate _ _ _).isSome at la lb
  change e.mapa _ _ = _ at xa xb
  change Can e _ _
  apply existsStep (c := (0,[.num 0]))
  simp only [Instr.step,ha,hb,Option.bind_eq_bind,Option.bind_some,Option.pure_def,ite_true,hd]
  simp [out,word,la,lb,xa,xb,guard,Option.pure_def]

theorem init (f : Holds x d ℓ)
    (ha : s.val ((ℓ.prog d).env t) a = some n) (hb : s.val ((ℓ.prog d).env t) b = some m)
    (ok : fits x n 8 && (mbCount (m%2^32)).isSome) : Can ((ℓ.prog d).env t) s (.mbInit a b) := by
  obtain ⟨hn,hm⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,hw⟩ := Option.isSome_iff_exists.mp (bytes (c := t.1) (t := t.2) f (.inl rfl) hn)
  obtain ⟨_,hc⟩ := Option.isSome_iff_exists.mp hm
  change Env.bytes ((ℓ.prog d).env t) _ 8 8 n = _ at hw
  apply existsStep (c := ())
  simp only [Instr.step,hw,hc,ha,hb,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
    Option.isSome_some]

theorem tail {L : Type} {e : Env Nat L} {xs : List (Src Nat)}
    (h : (a :: xs).mapM (s.val e) = some vs) : ∃ ws, xs.mapM (s.val e) = some ws := by
  simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,ht,_⟩ := h
  exact ⟨_,ht⟩

theorem post {w : Win} {sem tx} (f : Holds x d ℓ) (space : w = .sp .shared ∨ w = .cluster)
    (ha : s.val ((ℓ.prog d).env t) a = some n) (hb : s.val ((ℓ.prog d).env t) b = some m)
    (ok : fits x n 8 && (mbCount (m%2^32)).isSome)
    (inputs : [a,b,tx].mapM (s.val ((ℓ.prog d).env t)) = some vs) :
    Can ((ℓ.prog d).env t) s (.arrive sem w z a b tx) := by
  obtain ⟨hn,hm⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,hw⟩ := Option.isSome_iff_exists.mp (bytes (c := t.1) (t := t.2) f space hn)
  obtain ⟨_,hc⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨_,_,_,_,_,ht,_⟩ := mapM_three inputs
  change Env.bytes ((ℓ.prog d).env t) _ 8 8 n = _ at hw
  apply existsStep (c := (.num 0,0))
  simp only [Instr.step,hw,hc,ha,hb,ht,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
    Option.isSome_some]

theorem wait {hint : Option (Src Nat)} (f : Holds x d ℓ)
    (ha : s.val ((ℓ.prog d).env t) a = some n) (ok : fits x n 8)
    (inputs : (a::b::hint.toList).mapM (s.val ((ℓ.prog d).env t)) = some vs) :
    Can ((ℓ.prog d).env t) s (.waitLoop .acquire .cta z a .parity b [] z false hint) := by
  let e := (ℓ.prog d).env t
  obtain ⟨_,hw⟩ := Option.isSome_iff_exists.mp (bytes (c := t.1) (t := t.2) f (.inl rfl) ok)
  have args : ∃ v opt, s.val e b = some v ∧ hint.mapM (s.val e) = some opt := by
    cases hint with
    | none =>
      obtain ⟨_,_,_,h,_⟩ := mapM_two inputs
      exact ⟨_,_,h,rfl⟩
    | some h =>
      obtain ⟨_,_,r,_,hb,ht,_⟩ := mapM_three inputs
      exact ⟨_,some r,hb,by simp [e,Option.mapM,ht]⟩
  obtain ⟨_,_,hb,ht⟩ := args
  have exits : (Exits e z false (s.set z 1) &&
      (some (s.set z 0)).any (!Exits e z false ·)) = true := by
    simp [Exits,Guard.eval,TState.val,TState.set]
  change e.bytes _ 8 8 n = _ at hw
  change s.val e _ = _ at ha
  change Can e _ _
  apply existsStep (c := (.num 0,.num 0))
  simp only [Instr.step,hw,ha,hb,ht,iter,runBody,exits,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem commit (f : Holds x d ℓ)
    (ha : s.val ((ℓ.prog d).env t) a = some n) (ok : fits x n 8) :
    Can ((ℓ.prog d).env t) s (.commit a none) := by
  obtain ⟨_,hw⟩ := Option.isSome_iff_exists.mp (bytes (c := t.1) (t := t.2) f (.inr rfl) ok)
  change Env.bytes ((ℓ.prog d).env t) _ 8 8 n = _ at hw
  apply existsStep (c := [.num 0])
  simp [Instr.step,hw,ha,guard,Option.pure_def]

theorem named {L : Type} {e : Env Nat L} {f : BarForm Nat} (hf : f = .sync ∨ f = .arrive)
    (ha : s.val e a = some n) (hb : s.val e b = some m)
    (ok : n % 2^32 < 16 && (if m % 2^32 = 0 then f != .arrive else m % 2^32 % 32 == 0)) :
    Can e s (.bar a b f) := by
  obtain ⟨lt,count⟩ := Bool.and_eq_true_iff.mp ok
  have ad : s.barId e a = some ⟨n%2^32,of_decide_eq_true lt⟩ := by
    simp only [TState.barId,ha,Option.bind_eq_bind,Option.bind_some,dite_true,of_decide_eq_true lt]
  have avail : (e.barCount (m % 2^32) (f != .arrive)).isSome := by
    split at count
    · rw [Env.barCount,ite_eq_left ‹m%2^32 = 0›,ite_eq_left count]; rfl
    rw [Env.barCount,ite_eq_right ‹m%2^32 ≠ 0›,ite_eq_left (eq_of_beq count)]; rfl
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp avail
  apply existsStep (c := (((fun _ => none,.num 0,.num 0) : Meet),.num 0,.num 0))
  rcases hf with rfl | rfl <;> simp only [Instr.step,ad,hb,h,Option.bind_eq_bind,Option.bind_some,Option.pure_def] <;>
    simp [meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]

end Lachesis.Flow.Barriers.Footprints
