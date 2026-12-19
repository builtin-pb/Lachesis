import Proofs.Kit.Barriers.Dispatch.Records
import Proofs.Kit.Barriers.Continue.Words

/-!
# Mailbox signals at an instruction

Read the operands once for both uses of the monitor. A step with those
operands gives the indicated record. Where all three footprints fit,
each nonquiet signal also gives a step, so the continuation rule cannot
skip a mailbox operation.
-/

namespace Lachesis.Flow.Barriers.Mailbox.Monitor

open Front Exec.Protocol

variable {m : Monitor} {q : Cursor} {a : Signal}

private theorem arguments {get : Src Nat → Option Nat} {x xs y ys}
    (h : (x :: xs).mapM get = some (y :: ys)) : get x = some y ∧ xs.mapM get = some ys := by
  simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,List.cons.injEq] at h
  obtain ⟨_,hx,_,hs,rfl,rfl⟩ := h
  exact ⟨hx,hs⟩

private theorem selected {x y l r u v : Nat} (value : Bool → Signal)
    (test : (if x == l && y == u then some (value true) else
      if x == r && y == v then some (value false) else none) = some a) :
    ∃ f : Bool, x = (if f then l else r) ∧ y = (if f then u else v) ∧ a = value f := by
  split at test
  next yes =>
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    exact ⟨true,yes.1,yes.2,(Option.some.inj test).symm⟩
  split at test
  next yes =>
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    exact ⟨false,yes.1,yes.2,(Option.some.inj test).symm⟩
  contradiction

theorem signal_cases {line : Line} {get : Src Nat → Option Nat} {P : Line → Signal → Prop}
    (sig : m.signal q line get = some a)
    (quiet : ∀ (z : Line) vs, (Writers.inputs z.2).mapM get = some vs → m.band.allow z vs → P z .quiet)
    (init : ∀ x k (f : Bool), get x = some (if f then m.full else m.empty) →
      get k = some (if f then 1 else m.lanes) → P (none,.mbInit x k) (.init f))
    (post : ∀ dst x k tx (f : Bool), get x = some (if f then m.full else m.empty) →
      get k = some 1 → get tx = some (if f then 16 else 0) →
      P (none,.arrive (.strong (.relaxed,.release) .cta) .cluster dst x k tx)
        (if f then .expect else .ack))
    (send : ∀ x y, get x = some m.box → get y = some m.full →
      P (none,.tryCancel x y true) .send)
    (wait : ∀ dst x bit (hint : Option (Src Nat)) (f : Bool) vs,
      get x = some (if f then m.full else m.empty) →
      get bit = some (if f then q.odd else !q.odd).toNat → hint.toList.mapM get = some vs →
      P (none,.waitLoop .acquire .cta dst x .parity bit [] dst false hint) (.wait f)) :
    P line a := by
  unfold signal at sig
  obtain ⟨vs,hv,rest⟩ := Option.bind_eq_some_iff.mp sig
  split at rest
  next pass =>
    cases rest
    exact quiet _ _ hv pass
  obtain ⟨args,hx,ok⟩ := Option.bind_eq_some_iff.mp rest
  unfold classify at ok
  split at ok
  · obtain ⟨f,rfl,rfl,rfl⟩ := selected Signal.init ok
    exact init _ _ f (arguments hv).1 (arguments hx).1
  · obtain ⟨f,rfl,rfl,rfl⟩ := selected (fun f => if f then .expect else .ack) ok
    obtain ⟨hk,ht⟩ := arguments hx
    exact post _ _ _ _ f (arguments hv).1 hk (arguments ht).1
  · split at ok
    next yes =>
      simp only [Bool.and_eq_true,beq_iff_eq] at yes
      obtain ⟨rfl,rfl⟩ := yes
      cases ok
      obtain ⟨ha,ht⟩ := arguments hv
      exact send _ _ ha (arguments ht).1
    contradiction
  · split at ok
    · contradiction
    rename_i same
    simp only [bne_iff_ne,not_not] at same
    cases same
    obtain ⟨f,rfl,rfl,rfl⟩ := selected Signal.wait ok
    obtain ⟨hb,ht⟩ := arguments hx
    exact wait _ _ _ _ f _ (arguments hv).1 (by cases f <;> exact hb) ht
  contradiction

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {g : Guard Nat} {i : Instr Nat} {s s' : State} {x : Var} {inp : Inputs}
  {v : String} {u : Uses} {r : StepOut Loc}

local notation "e" => Prog.env (KLaunch.prog ℓ d) t

theorem signal_can (holds : Footprints.Holds x d ℓ)
    (full : Footprints.fits x m.full 8) (empty : Footprints.fits x m.empty 8)
    (box : Footprints.fits x m.box 16) (count : (mbCount (m.lanes % 2^32)).isSome)
    (sig : m.signal q (g,i) (s.val e) = some a) (active : a ≠ .quiet) :
    g = none ∧ i.mask = none ∧ Can e s i := by
  have fit (f : Bool) : Footprints.fits x (if f then m.full else m.empty) 8 := by
    cases f <;> assumption
  have one : (mbCount (1 % 2^32)).isSome := by decide
  refine signal_cases (P := fun z a => a ≠ .quiet → z.1 = none ∧ z.2.mask = none ∧ Can e s z.2)
    sig ?_ ?_ ?_ ?_ ?_ active
  · exact fun _ _ _ _ ne => (ne rfl).elim
  · intro x k f hx hk _
    exact ⟨rfl,rfl,Footprints.init holds hx hk
      (Bool.and_eq_true_iff.mpr ⟨fit f,by cases f <;> assumption⟩)⟩
  · intro dst x k tx f hx hk htx _
    refine ⟨rfl,rfl,Footprints.post (vs := [if f then m.full else m.empty,1,if f then 16 else 0])
      holds (.inr rfl) hx hk (Bool.and_eq_true_iff.mpr ⟨fit f,one⟩) ?_⟩
    simp [List.mapM_cons,hx,hk,htx]
  · intro x y hx hy _
    exact ⟨rfl,rfl,Footprints.request holds hx hy (Bool.and_eq_true_iff.mpr ⟨box,full⟩)⟩
  · intro dst x bit hint f vs hx hb ht _
    refine ⟨rfl,rfl,Footprints.wait
      (vs := (if f then m.full else m.empty) :: (if f then q.odd else !q.odd).toNat :: vs)
      holds hx (fit f) ?_⟩
    simp [List.mapM_cons,hx,hb,ht]

private theorem count_value {n : Nat} {k : MbCount} (lt : n < 2^32)
    (count : mbCount (n % 2^32) = some k) : k.val = n := by
  rw [Nat.mod_eq_of_lt lt] at count
  unfold mbCount at count
  split at count <;> first | cases count; rfl | contradiction

theorem signal_record (shape : ℓ.cluster = (1,1,1)) (unpaired : d.paired = false)
    (single : ∃ bytes align init, (d.vars ℓ.dyn).vars.filter (·.space == .shared) =
      [⟨v,.shared,inp.base,bytes,align,init⟩])
    (addressed : Addressed e inp (LocalWord.fp v t.1)) (supports : uses i = some u)
    (base : inp.base ≤ m.band.first) (lanes : m.lanes < 2^32)
    (sig : m.signal q (g,i) (s.val e) = some a) (ht : Took e s i r s') :
    m.Record v inp.base t.1 q r a := by
  have low (f : Bool) : inp.base ≤ (if f then m.full else m.empty) := by
    simp only [band] at base
    split <;> omega
  refine signal_cases (P := fun z a => uses z.2 = some u → Took e s z.2 r s' →
    m.Record v inp.base t.1 q r a) sig ?_ ?_ ?_ ?_ ?_ supports ht
  · rintro ⟨guard,z⟩ vs hv pass hu take home byte inside
    let p : Marked ℓ d t.1 t.2 := ⟨m.band,v,inp.base,shape,unpaired,single,home,byte,inside⟩
    exact Marked.no_writes (p := p) (g := guard) rfl addressed hu ⟨vs,hv,pass⟩ take
  · rintro x k f hx hk _ ⟨⟨⟩,step⟩
    simp only [Instr.step,hx,hk,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hfp,c,hc,rfl,_⟩ := step
    rw [addressed.bytes (.inl rfl) (low f) hfp]
    exact ⟨c,count_value (by split <;> omega) hc,rfl⟩
  · rintro dst x k tx f hx hk htx _ ⟨⟨y,_⟩,step⟩
    simp only [Instr.step,hx,hk,htx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hfp,c,hc,rfl,_⟩ := step
    rw [addressed.bytes (.inr rfl) (low f) hfp,count_value (by decide) hc]
    cases f <;> exact ⟨y,rfl⟩
  · intro x y hx hy _ take
    obtain ⟨_,_,_,response,w,hval,bytes,word,rec⟩ := addressed.cancellation hy take
    obtain rfl := Option.some.inj (hx.symm.trans hval)
    obtain ⟨_,_,_,array⟩ := single
    have atBox : inp.base ≤ m.box := by simp only [band] at base; omega
    rw [(shared_bytes (c := t.1) (t := t.2) shape array (.inr rfl) atBox bytes).2,
      addressed.bytes (.inr rfl) (low true) word] at rec
    exact ⟨response,w,rec⟩
  · rintro dst x bit hint f vs hx hb _ _ ⟨⟨y,z⟩,step⟩
    simp only [Instr.step,hx,hb,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hfp,_,_,_,_,_,_,rfl,_⟩ := step
    have odd (b : Bool) : Phase.parity.odd b.toNat = b := by cases b <;> rfl
    rw [addressed.bytes (.inl rfl) (low f) hfp,odd]
    exact ⟨y,z,rfl⟩

end Lachesis.Flow.Barriers.Mailbox.Monitor
