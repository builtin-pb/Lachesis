import Proofs.FA4.Flow.Reply
import Proofs.FA4.Stats.Order
import Proofs.FA4.Protocol.Emission
import Proofs.Kit.Value.Scalar
import Proofs.Kit.Value.Transfer

/-!
# One scalar sent from the softmax lane to correction

The two paths provide the physical endpoints, publication and retirement
order. Every overlapping writer belongs to this producer. Program order
settles earlier writes and uniqueness within one instruction handles the
equal case. The resulting four bytes give the receiving register.
-/

namespace Lachesis.FA4.Out

open Front Flow Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p q : Point} {i j a n src dst : Nat} {addr addr' : Src Nat}
  {x : ThreadTape d runs t}

structure Channel (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t u : Thread ℓ) (p q : Point) (a : Nat) : Prop where
  cta : t.1 = u.1
  store : ∀ {i r}, (runs t)[i]? = some r → f.pos t i = p →
    ∃ z, r = ⟨[[.acc ⟨four t.1 a,.write .weak z⟩]], []⟩
  load : ∀ {j r}, (runs u)[j]? = some r → f.pos u j = q →
    ∃ v, r = ⟨[[.acc ⟨four u.1 a,.read .weak .ret v⟩]], []⟩
  order : ∀ {w r i j z v}, At f G t p 0 w → At f G u q 0 r →
    G.ev w = .own t (t,i) 0 (.acc ⟨four t.1 a,.write .weak z⟩) →
    G.ev r = .own u (u,j) 0 (.acc ⟨four u.1 a,.read .weak .ret v⟩) →
    G.BasePath w r ∧ ∀ {x l}, G.Writes x → G.In x l → G.In r l → ¬G.IsInit x →
      ∃ k, At f G t k 0 x ∧ G.tcgen05 x = false ∧ G.proxy x = .generic ∧
        (p < k → r ≠ x → G.Cause r x)

/-- A later producer instruction for the same statistic must wait for
this consumer. The two schedulers differ in how they number these
phases and identify the statistic region in the memory trace. -/
theorem Channel.of_exchange {B : Type} {D : Stats.Exchange ℓ B} {b : B}
    (H : D.Synchronized d f G) (hw : D.Uses b t true) (hr : D.Uses b u false)
    (hc : t.1 = u.1)
    (phase : ∀ {b' : B}, D.extra b = D.extra b' → D.point b true < D.point b' true →
      D.phase b < D.phase b')
    (region : ∀ {x j}, j < 4 → G.Writes x → ¬G.IsInit x →
      G.In x (shared u.1 (D.addr b+j)) → D.Touch f G x) :
    Channel f G t u (D.point b true) (D.point b false) (D.addr b) := by
  refine ⟨hc,fun hit pos => H.record hit hw pos,fun hit pos => H.record hit hr pos,?_⟩
  intro w r i j z v atW atR ew er
  have read : D.Hit f G u b false r := ⟨hr,atR,_,_,er⟩
  obtain ⟨p,q,hp,hq,send⟩ := H.publish read hw hc rfl le_rfl
  refine ⟨send.transfer H.events.upTo atW atR hp hq
    (by simp [Exec.tcgen05,ew]) read.plain.1,?_⟩
  intro x l hx lx lr hn
  obtain ⟨j,hj,rfl⟩ := read.byte.mp lr
  obtain ⟨t',b',wr,hit⟩ := region hj hx hn lx
  obtain rfl := hit.writes.mp hx
  obtain ⟨hc',hrow,hextra⟩ := read.overlap hit lr lx
  obtain rfl : t = t' := Prod.ext (hc.trans hc') (Fin.ext
    ((show t.2.val = D.row b from hw.2).trans (hrow.trans (show t'.2.val = D.row b' from hit.uses.2).symm)))
  exact ⟨_,hit.point,hit.plain.1,hit.plain.2,fun h =>
    H.retired read hit hc' hrow (phase hextra h)⟩

theorem Channel.receive (ch : Channel f G t u p q a) (ev : (ℓ.prog d).Executes runs G)
    (ha : G.Admitted) (hi : i < (runs t).length) (hp : f.pos t i = p)
    (hs : d.body[(x.st i).pc]? = some (none,.st .weak (.sp .shared) 4 addr [.reg src]))
    (hv : (x.st i).regs src = some n) (hn : n < 2^32)
    (hj : j < (runs u).length) (hq : f.pos u j = q)
    {y : ThreadTape d runs u}
    (hl : d.body[(y.st j).pc]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr')) :
    (y.st (j+1)).regs dst = some n := by
  classical
  have hw := List.getElem?_eq_getElem hi
  have hr := List.getElem?_eq_getElem hj
  obtain ⟨z,sw⟩ := ch.store hw hp
  have step := x.step hw
  have send := took hs rfl step.fault step
  rw [sw] at send
  obtain rfl : z = n := (send.stored hv).trans (Nat.mod_eq_of_lt hn)
  obtain ⟨w,ew⟩ := ev.own_of (k:=0) (j:=0)
    (x:=.acc ⟨four t.1 a,.write .weak z⟩) hw (by rw [sw]; rfl)
  obtain ⟨v,sr⟩ := ch.load hr hq
  obtain ⟨r,er⟩ := ev.own_of (k:=0) (j:=0)
    (x:=.acc ⟨four u.1 a,.read .weak .ret v⟩) hr (by rw [sr]; rfl)
  have atW : At f G t p 0 w := ⟨_,_,hi,hp,ew⟩
  obtain ⟨path,others⟩ := ch.order atW ⟨_,_,hj,hq,er⟩ ew er
  have nw : ¬G.IsInit w := by simp [Exec.IsInit,ew]
  have nr : ¬G.IsInit r := by simp [Exec.IsInit,er]
  have pw : G.proxy w = .generic := by simp [Exec.proxy,ew]
  have pr : G.proxy r = .generic := by simp [Exec.proxy,er]
  have tw : G.tcgen05 w = false := by simp [Exec.tcgen05,ew]
  have fp : G.fp r = four u.1 a := by simp [Exec.fp,er,Ev.fp]
  have same : G.rv r = G.wv w := by
    refine (Exec.read_between ha (by simp [Exec.Reads,Exec.acc?,er,Op.reads]) nr
      (by simp [Exec.IsNc,er]) (by simp [Exec.Writes,Exec.acc?,ew,Op.writes]) nw
      (by simp [Exec.fp,ew,er,ch.cta,Ev.fp]) (ha.base_cause path pw pr)
      (ha.base_ne path) ?_).2 (.inr ⟨z,8,by simp [Exec.wv,Exec.acc?,ew],?_,by rw [fp]; exact hn⟩)
    · rintro x hx ⟨l,lx,lr⟩ nx ne nr'
      obtain ⟨k,atX,tx,px,later⟩ := others hx lx lr nx
      rcases Point.trichotomy k p with h|rfl|h
      · exact .inl (ha.base_cause
          (Exec.path_plain (atX.po ev.upTo atW h) (.inl tx) tw) px pw)
      · exact (ne (atX.same_event atW ev.upTo hw hp (by rw [sw]; rfl))).elim
      exact .inr (later h (Ne.symm nr'))
    intro l h
    rw [fp] at h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rw [ev.space]
    rfl
  obtain rfl : v = .num z := by simpa [Exec.rv,Exec.wv,Exec.acc?,er,ew,Op.rv?] using same
  have step' := y.step hr
  have got := took hl rfl step'.fault step'
  rw [sr] at got
  exact got.received.trans (congrArg some (Nat.mod_eq_of_lt hn))

#print axioms Channel.receive
end Lachesis.FA4.Out
