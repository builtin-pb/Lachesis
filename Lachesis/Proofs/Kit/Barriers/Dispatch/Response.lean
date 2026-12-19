import Proofs.Kit.Barriers.Dispatch.Traversal
import Proofs.Kit.Barriers.Exchange.Words
import Proofs.Kit.Barriers.Exchange.Transfer

/-!
# Querying an actual response

The full and empty phases give one reads-from source per byte. In
particular, the two vector elements need not be assumed to agree on
the issue they are observing. The scheduler fixes what their combined
value means, including on an admitted restriction.
-/

namespace Lachesis.Front.KLaunch

open Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {W E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {p : Plan W E} {full empty : W} {T : E → Prop} {age : E → Nat}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i w a b : E} {r n lo hi : Nat}

def Delivery (ℓ : KLaunch) (d : KDecoded) (runs : (Fin ℓ.nctas × Fin ℓ.nthreads) → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (i : E) (r : Nat) :=
  ∃ t n, G.ev i = .own t (t,n) 0 (.issue (.tryCancel r)) ∧
    let get := fun e => bits r (clcField e).1 (clcField e).2
    let pos := (get .x,get .y,get .z)
    if r.testBit clcSuccess then
      Inside ℓ.grid pos ∧ (ℓ.prog d).Cancels runs t n (linearIndex ℓ.grid pos) ∧
        G.answer r = some (some (linearIndex ℓ.grid pos))
    else G.answer r = some none

def Vector (ℓ : KLaunch) (d : KDecoded) (runs : (Fin ℓ.nctas × Fin ℓ.nthreads) → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (i : E) (lo hi : Nat) :=
  let value := (AluOp.pack 64).apply [lo,hi]
  ℓ.Delivery d runs G i value ∧ lo = bits value 0 64 ∧ hi = bits value 64 64

theorem received (hs : (ℓ.prog d).Scheduled runs) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (ha : G.Admitted) (R : p.Rules G)
    (issue : G.ev i = .own t (t,n) 0 (.issue (.tryCancel r)))
    (write : G.ev w = .unit i ⟨G.fp a ++ G.fp b,.write .weak r⟩)
    (hw : T w)
    (span : ∀ l ∈ G.fp w, (G.space l).bits = 8 ∧ p.Exchange G full empty l T age ∧
      (∀ v, G.Writes v → G.In v l → ¬G.IsInit v → T v) ∧
      (∀ v, G.Writes v → G.In v l → G.SameUnit v w → v = w))
    (elem : ∀ y ∈ [a,b], T y ∧ G.Reads y ∧ ¬G.IsInit y ∧ ¬G.IsNc y ∧
      (G.fp y).length = 8 ∧ age w = age y)
    (low : Loaded 8 (G.rv a) lo) (high : Loaded 8 (G.rv b) hi) :
    ℓ.Vector d runs G i lo hi := by
  obtain ⟨_,_,_,hn,_,_,_,_,_,ans⟩ := hx
  obtain ⟨m,j,eq,_,event⟩ := Prog.own_name hn issue
  obtain rfl := (Prod.mk.inj eq).2
  have ok : (clcAnswer (ℓ.clusters) r).isSome := hs.1 _ _ _ _ event
  have bound : r < 2^128 := by
    by_contra bad
    simp only [clcAnswer,ite_eq_left (le_of_not_gt bad)] at ok
    contradiction
  have fp : G.fp w = G.fp a ++ G.fp b := by unfold Exec.fp; rw [write]; rfl
  have matchValue : (AluOp.pack 64).apply [lo,hi] = r ∧ lo = bits r 0 64 ∧ hi = bits r 64 64 := by
    apply ha.loaded_pair (show G.wv w = .num r from by rw [Exec.wv,Exec.acc?,write])
      bound fp (fun l hl => (span l hl).1) _ low high
    intro y hy
    obtain ⟨ty,read,yn,nc,len,same⟩ := elem y hy
    refine ⟨read,yn,len,?_⟩
    intro l yl
    have wl : G.In w l := by
      rw [Exec.In,fp,List.mem_append]
      rcases List.mem_cons.mp hy with rfl | h
      · exact .inl yl
      obtain rfl := List.mem_singleton.mp h
      exact .inr yl
    obtain ⟨_,exchange,writers,one⟩ := span l wl
    have wr : G.Writes w := by simp [Exec.Writes,Exec.acc?,write,Op.writes]
    have ni : ¬G.IsInit w := by rintro ⟨_,_,e⟩; cases write.symm.trans e
    have ne : w ≠ y := by
      rintro rfl
      simp [Exec.Reads,Exec.acc?,write,Op.reads] at read
    exact exchange.current R ha hw ty wl yl wr read ni yn nc ne same writers (fun v hv h _ _ => one v hv h)
  unfold Vector
  dsimp only
  rw [matchValue.1]
  refine ⟨⟨t,n,issue,?_⟩,matchValue.2⟩
  · rw [ans]
    dsimp only
    split
    · rename_i success
      cases e : clcAnswer (ℓ.clusters) r with
      | none => simp [e] at ok
      | some res =>
        cases res with
        | none => exact (no_cancel success e).elim
        | some c =>
          obtain ⟨inside,eq⟩ := answer_inside e
          rw [eq]
          exact ⟨inside,⟨r,j,event,e⟩,e⟩
    · rename_i fail
      change clcAnswer (ℓ.clusters) r = _
      simp [clcAnswer,fail]
      exact bound

end Lachesis.Front.KLaunch

/-!
## From actual query tests to scheduler success and a serial stream

No agreement about the bits read by different lanes, serial issue
order, or success of an earlier request is a premise. The local path
condition is that issuing again used the preceding true test.
-/

namespace Lachesis.Front.KLaunch

open Exec Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {W E : Type}
  {runs : (Fin ℓ.nctas × Fin ℓ.nthreads) → List (StepOut Loc)}
  {G : Exec (ids ((Fin ℓ.nctas × Fin ℓ.nthreads)) Nat Nat Loc) E}
  {p : Plan W E} {full empty : W} {T : E → Prop} {age : E → Nat}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat} {c k : Nat} {xs : List Loc}

structure Replies (ℓ : KLaunch) (G : Exec (ids ((Fin ℓ.nctas × Fin ℓ.nthreads)) Nat Nat Loc) E)
    (index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat) (c : Nat)
    (p : Plan W E) (full empty : W) (k : Nat) (xs : List Loc)
    (T : E → Prop) (age : E → Nat) : Prop where
  rules : p.Rules G
  slot : k < (p.mode full).slots
  payload : ∀ l ∈ xs, (G.space l).bits = 8 ∧ p.Bulk G full empty k l T age ∧
    ∀ {y}, ¬G.IsInit y → G.IsMemOp y → G.In y l → T y
  localCTA : ∀ {y}, T y → G.cluOf y = c
  ordinary : ∀ {y}, T y → G.Reads y → ¬G.Writes y
  nomap : ∀ {y}, T y → G.proxy y ≠ .tensormap
  request : ∀ {m i}, G.Request index c m i →
    ∃ (t : (Fin ℓ.nctas × Fin ℓ.nthreads)), ∃ n r a w, G.ev i = .own t (t,n) 0 (.issue (.tryCancel r)) ∧
      p.arr full m k a ∧ G.issueOf a = some i ∧
      G.ev w = .unit i ⟨xs,.write .weak r⟩ ∧ T w ∧ age w = m ∧
      ∀ v, G.issueOf v = some i → G.WriteOnly v → v = w
  signal : ∀ {m a}, p.arr full m k a → ∃ i, G.issueOf a = some i ∧ G.Request index c m i
  guard : ∀ {m i}, G.Request index c (m+1) i →
    ∃ q, p.wait full (m+1) q ∧ G.po q i ∧
      ∃ a b lo hi, xs = G.fp a ++ G.fp b ∧
        (∀ y ∈ [a,b], T y ∧ G.Reads y ∧ ¬G.IsInit y ∧ (G.fp y).length = 8 ∧ age y = m) ∧
        Loaded 8 (G.rv a) lo ∧ Loaded 8 (G.rv b) hi ∧
        ((AluOp.pack 64).apply [lo,hi]).testBit clcSuccess

namespace Replies
variable (F : ℓ.Replies G index c p full empty k xs T age)
  (ha : G.Admitted) (nc : ∀ y, ¬G.IsNc y)

include F ha nc

theorem delivery (hs : (ℓ.prog d).Scheduled runs) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    {m j a b lo hi} (ask : G.Request index c m j)
    (sp : xs = G.fp a ++ G.fp b)
    (read : ∀ y ∈ [a,b], T y ∧ G.Reads y ∧ ¬G.IsInit y ∧ (G.fp y).length = 8 ∧ age y = m)
    (low : Loaded 8 (G.rv a) lo) (high : Loaded 8 (G.rv b) hi) :
    ℓ.Vector d runs G j lo hi := by
  obtain ⟨t,n,r,_,w,ev,_,_,write,tw,num,one⟩ := F.request ask
  exact received (empty := empty) (age := age) hs hx ha F.rules ev
    (sp ▸ write : G.ev w = .unit j ⟨G.fp a ++ G.fp b,.write .weak r⟩) tw (by
      intro l hl
      have inside : l ∈ xs := by simpa [Exec.fp,write] using hl
      obtain ⟨bits,bulk,cover⟩ := F.payload _ inside
      refine ⟨bits,bulk.exchange F.rules ha F.ordinary F.nomap,fun _ wr hit ni => cover ni (.inr wr) hit,?_⟩
      rintro v wr hit ⟨u,iv,iw⟩
      have eq : j = u := by simpa [Exec.issueOf,write] using iw
      subst u
      have ni : ¬G.IsInit v := by rintro ⟨_,_,h⟩; simp [Exec.issueOf,h] at iv
      exact one v iv ⟨wr,fun rd => F.ordinary (cover ni (.inr wr) hit) rd wr⟩) (by
      intro y hy
      obtain ⟨ty,rd,ni,len,mk⟩ := read y hy
      exact ⟨ty,rd,ni,nc _,len,num.trans mk.symm⟩) low high

theorem serial (hs : (ℓ.prog d).Scheduled runs) (hx : (ℓ.prog d).ExecutesUpTo runs G) :
    G.Serial index c p full k := by
  refine ⟨F.rules,F.slot,?_,?_⟩
  · intro m i req
    obtain ⟨_,_,_,a,_,_,arr,issued,_⟩ := F.request req
    exact ⟨a,arr,issued⟩
  intro m i req
  obtain ⟨q,hq,po,a,b,lo,hi,sp,read,low,high,test⟩ := F.guard req
  refine ⟨q,hq,po,?_⟩
  intro z arr
  obtain ⟨j,sig,ask⟩ := F.signal arr
  obtain ⟨⟨t,n,ev,ans⟩,_⟩ := F.delivery ha nc hs hx ask sp read low high
  refine ⟨_,sig,ask,t,(t,n),(AluOp.pack 64).apply [lo,hi],?_⟩
  dsimp only at ans
  rw [ite_eq_left test] at ans
  exact ⟨_,ev,ans.2.2⟩

theorem observes {m i} (ask : G.Request index c m i) :
    ∀ v l y, G.issueOf v = some i → G.WriteOnly v → G.rf v l y → G.IsThread y →
      c = G.cluOf y ∧ ∃ q n, p.wait full n q ∧ m < n ∧ G.po q y := by
  intro v l y iv wo rf thread
  obtain ⟨_,_,_,_,w,_,_,_,write,_,num,one⟩ := F.request ask
  obtain rfl := one v iv wo
  obtain ⟨_,rd,hit,inY⟩ := ha.wf.rf_wf _ _ _ rf
  have inside : l ∈ xs := by simpa [Exec.In,Exec.fp,write] using hit
  obtain ⟨_,bulk,cover⟩ := F.payload _ inside
  obtain ⟨_,_,_,_,atY⟩ := thread
  have ni := Exec.not_init_own atY
  have ty := cover ni (.inl rd) inY
  have eq := (bulk.seen F.rules ha F.ordinary F.nomap ty ni (nc y)
    (fun _ wr hl hn => cover hn (.inr wr) hl) rf).2
  obtain ⟨⟨q,wait,po⟩,_⟩ := bulk.consume ty inY rd
  exact ⟨(F.localCTA ty).symm,_,_,wait,by omega,po⟩

omit F in
theorem no_retry (hs : (ℓ.prog d).Scheduled runs) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat)
    (streams : ∀ {c m i}, G.Request index c m i →
      ∃ (p : Plan W E), ∃ f e k xs T age, ℓ.Replies G index c p f e k xs T age) :
    ¬G.RetryCancel := by
  apply Exec.Serial.no_retry (W := W) ha index
  intro c m i h
  obtain ⟨_,_,_,_,_,_,_,run⟩ := streams h
  exact ⟨_,_,_,run.serial ha nc hs hx,run.observes ha nc h⟩

end Replies

end Lachesis.Front.KLaunch
