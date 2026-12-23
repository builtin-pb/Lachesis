import Proofs.Snapshot.Fp8Gemm.Prologue.Initialized
import Proofs.Snapshot.Shared.Protocol.Debt
import Proofs.Snapshot.Shared.Project.Query

/-!
# Connecting event ledgers to shared words

One direction extracts the physical update or query at a ledger
position. In the reverse direction an arbitrary overlapping write
must belong to the prologue or to the word's ledger. The reverse
direction on queries is not required. A stalled probe may be the
only active query and its blocking event is then outside the cut.

`Ring` asks only what differs between the kernel's rings: where the
words lie, which record makes each payment and which query asks for
it. The rest of an `Account` follows for all of them.
-/
namespace Lachesis.Gemm
open Front Project Prologue

variable {ℓ : KLaunch} {a b c : Nat} {E W R : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {L : Protocol.Trace W R E}

structure Account (v : View h runs G) (L : Protocol.Trace W R E) where
  owner : W → Fin ℓ.nctas
  offset : W → Nat
  aligned : ∀ w, Aligned (offset w)
  count : ∀ w, L.kind w = .mbar (amount (ℓ.clusters.rank (owner w)) (offset w))
  cover : ∀ {w e p}, G.Writes e → ¬G.IsInit e → p ∈ bytes (owner w) (offset w) 8 →
    G.In e p → early v e ∨ L.Edit w e
  pay : ∀ {w n i e}, L.Post w n i e →
    G.upd? e = some ((L.batch w n).update (L.kind w) n i) ∧
    G.fp e = bytes (owner w) (offset w) 8 ∧ (¬early v e → Uses v (owner w) e)
  test : ∀ {w n q}, L.Ask w n q →
    L.Operand G w n q ∧ G.obj q ∧ G.fp q = bytes (owner w) (offset w) 8

/-- Record `i` of thread `t`, in the cluster of `u`, pays `n` arrivals and `m` bytes at the word `ls` by `e`, itself or through its issue.
A cluster event follows a fence. -/
def Pays (v : View h runs G) (u : Fin ℓ.nctas) (e : E) (t : Thread ℓ) (i : Nat) (ls : List Loc) (n : Nat) (m : Int) : Prop :=
  InCluster ℓ u t ∧ (v.name e).record = some (t,i) ∧ G.upd? e = some (.mb n m) ∧ G.fp e = ls ∧
  ∃ f k ev, (v.name f).record = some (t,i) ∧ G.ev f = .own t (t,i) k ev ∧
    (G.tcgen05 f = false ∨ ∃ b j l, j < i ∧ 372 ≤ ((v.run t).st j).pc ∧ G.ev b = .own t (t,j) l (.fence .tcAfter)) ∧
    (f = e ∨ G.issueOf e = some f ∧ ¬G.Writes f)

namespace Pays
variable {u : Fin ℓ.nctas} {t : Thread ℓ} {i j k q r n : Nat} {m : Int} {e f : E} {ls ls' : List Loc} {z : Val} {p : Bool}

theorem own {s : Strength (Rd × Wr)} {o : Option (Use .thread)} (here : InCluster ℓ u t) (pos : v.name e = .own t i k q)
    (ev : G.ev e = .own t (t,i) k (.acc ⟨ls,.rmw s (.mb n m) o z⟩)) : Pays v u e t i ls n m :=
  ⟨here,by rw [pos]; rfl,by rw [Exec.upd?,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; rfl,
    e,_,_,by rw [pos]; rfl,ev,.inl (by rw [Exec.tcgen05,ev]),.inl rfl⟩

theorem unit {a : AsyncOp} (here : InCluster ℓ u t) (pos : v.name e = .unit t i q j) (atF : v.name f = .own t i k r)
    (issue : G.ev f = .own t (t,i) k (.issue a)) (ev : G.ev e = .unit f (.signal ls (.mb n m) z))
    (order : G.tcgen05 f = false ∨ ∃ b j l, j < i ∧ 372 ≤ ((v.run t).st j).pc ∧ G.ev b = .own t (t,j) l (.fence .tcAfter)) :
    Pays v u e t i ls n m :=
  ⟨here,by rw [pos]; rfl,by rw [Exec.upd?,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; rfl,
    f,_,_,by rw [atF]; rfl,issue,order,.inr ⟨by rw [Exec.issueOf,ev],by simp [Exec.Writes,Exec.acc?,issue]⟩⟩

theorem held (pay : Pays v u e t i ls n m) : Project.Held G t i e := by
  obtain ⟨_,_,upd,_,f,k,ev,_,atF,_,rfl|⟨issue,no⟩⟩ := pay
  · have facts := Protocol.update_facts upd rfl
    exact .object atF facts.2.2.1 facts.1
  exact .asynchronous atF issue no

/-- A payment follows each earlier wait of its thread. -/
theorem after (pay : Pays v u e t i ls n m) (lt : j < i) (wait : Query (runs t) j ls' p) :
    ∃ q, v.name q = .own t j 1 0 ∧ G.Before q e :=
  v.index.wait_before pay.held (v.index.record pay.2.1) lt wait

end Pays

/-- What a ring of mbarrier words in a cluster is. -/
structure Ring (v : View h runs G) (u : Fin ℓ.nctas) (L : Protocol.Trace W R E) where
  rank : W → Fin 4
  offset : W → Nat
  aligned : ∀ w, Aligned (offset w)
  count : ∀ w, L.kind w = .mbar (amount (rank w) (offset w))
  apart : ∀ {w w'}, rank w = rank w' → offset w = offset w' → w = w'
  source : ∀ {w e x k out j}, G.Writes e → (v.name e).record = some (place h u x,k) → (runs (place h u x))[k]? = some out →
    Touch out (Traffic.octet (ℓ.clusters.cta u (rank w)) (offset w+j)) true → G.In e (Traffic.octet (ℓ.clusters.cta u (rank w)) (offset w+j)) →
    j < 8 → 372 ≤ ((v.run (place h u x)).st k).pc → ∃ w', L.Edit w' e
  pay : ∀ {w n i e}, L.Post w n i e → ∃ t k, Pays v u e t k (bytes (ℓ.clusters.cta u (rank w)) (offset w) 8)
    ((L.batch w n).weight i) ((L.batch w n).bytes i)
  ask : ∀ {w n q}, L.Ask w n q → ∃ t k, v.name q = .own t k 1 0 ∧
    Query (runs t) k (bytes (ℓ.clusters.cta u (rank w)) (offset w) 8) (n%2 == 0) ∧
    ∀ m, n = m+2 → ∃ p, L.Ask w (m+1) p ∧ G.po p q

/-- The words' CTAs, their payments and their queries as the reader of an accounted word needs them. -/
def Ring.account {u : Fin ℓ.nctas} (C : Ring v u L) : Account v L where
  owner w := ⟨ℓ.clusters.cta u (C.rank w),(h.member u.isLt (C.rank w).isLt).1⟩
  offset := C.offset
  aligned := C.aligned
  count w := by rw [C.count]; simp only [(h.member u.isLt (C.rank w).isLt).2.1]
  cover {w e p} wr real mem point := by
    obtain ⟨j,lt,rfl⟩ := List.mem_map.mp mem
    have hi := List.mem_range.mp lt
    obtain ⟨t,k,out,pos,row,hit⟩ := Touch.write v.index.atName wr point real
    refine or_iff_not_imp_left.mpr fun late => ?_
    have here : InCluster ℓ u t := (hit.locality (d := program) h.admits.tiles t.1.isLt ((v.run t).step row)).symm.trans
      (h.member u.isLt (C.rank w).isLt).2.2
    obtain ⟨x,rfl⟩ := place_covers h here
    obtain ⟨w',edit⟩ := C.source wr pos row hit point hi (le_of_not_gt fun lt => late ⟨_,_,pos,lt⟩)
    obtain ⟨n,i,post⟩ := id edit
    obtain ⟨_,_,_,_,_,fp,_⟩ := C.pay post
    rw [Exec.In,fp] at point
    obtain ⟨same,lo,hi'⟩ := Traffic.within point
    have al := (C.aligned w).2
    have al' := (C.aligned w').2
    have rank := (h.member u.isLt (C.rank w).isLt).2.1.symm.trans ((congrArg ℓ.clusters.rank same).trans
      (h.member u.isLt (C.rank w').isLt).2.1)
    exact C.apart (Fin.ext rank) (by omega) ▸ edit
  pay post := by
    obtain ⟨t,i,here,pos,upd,fp,f,k,ev,atF,own,order,kind⟩ := C.pay post
    exact ⟨by rw [upd,C.count]; rfl,fp,fun late => ⟨t,i,f,k,ev,here.trans (h.member u.isLt (C.rank _).isLt).2.2.symm,atF,
      le_of_not_gt fun lt => late ⟨t,i,pos,lt⟩,own,order,kind⟩⟩
  test ask := by
    obtain ⟨t,k,pos,row,prev⟩ := C.ask ask
    obtain ⟨s,b,ev⟩ := v.index.query pos row
    refine ⟨?_,by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; rfl⟩
    rw [Protocol.Trace.Operand,C.count]
    exact ⟨⟨s,b,.inl (by rw [Exec.acc?,ev]; rfl)⟩,prev⟩

namespace Account

variable (A : Account v L) {w : W} {e : E}

def location (w : W) := bytes (A.owner w) (A.offset w) 8

theorem on_word (activity : L.On w e) : G.obj e ∧ G.fp e = A.location w := by
  rcases activity with ⟨n,i,p⟩ | ⟨n,q⟩
  · obtain ⟨upd,fp,_⟩ := A.pay p
    exact ⟨(Protocol.update_facts upd (Protocol.Batch.update_object _ _ _ _)).2.2.1,fp⟩
  exact (A.test q).2

theorem object_at (present : ∃ e, G.obj e ∧ G.fp e = A.location w) :
    ∃ z, Protocol.Object G z (L.Edit w) ∧
      G.wv z = (L.batch w 0).state (L.kind w) 0 ∅ ∧ G.fp z = A.location w := by
  have later {y} (wr : G.Writes y) (real : ¬G.IsInit y)
      (atByte : ∃ p ∈ A.location w, G.In y p) (late : ¬early v y) : Uses v (A.owner w) y := by
    obtain ⟨p,mem,point⟩ := atByte
    obtain ⟨n,i,pos⟩ := (A.cover (w := w) wr real mem point).resolve_left late
    exact (A.pay pos).2.2 late
  obtain ⟨z,t,i,hz,unique,published⟩ := initialized v _ (A.aligned w) later present
  have word : G.fp z = A.location w := by rw [Exec.fp,hz]; rfl
  have same {y : E} (active : L.On w y) : G.SameFp y z := by
    intro l
    rw [Exec.In,Exec.In,word,(A.on_word active).2]
  refine ⟨z,⟨?_,?_,?_,?_,fun _ post => same (.inl post),
    fun y obj loc => .inr (published y obj loc)⟩,?_,word⟩
  · rw [show (fun l => G.In z l) = (fun l => l ∈ A.location w) from
      funext fun l => by rw [Exec.In,word]]
    exact ⟨_,List.mem_map.mpr ⟨0,by simp,rfl⟩⟩
  · rw [Exec.Writes,Exec.acc?,hz]; rfl
  · simp [Exec.Reads,Exec.acc?,hz,Op.reads,Op.mapR]
  · intro y wr ov
    by_cases fresh : G.IsInit y
    · exact .inl ⟨fresh,by simp [Exec.IsInit,hz]⟩
    right
    obtain ⟨l,atY,atZ⟩ := ov
    have inWord : l ∈ A.location w := word ▸ atZ
    exact (A.cover (w := w) wr fresh inWord atY).imp_left (unique y wr ⟨l,atY,atZ⟩)
  rw [Exec.wv,Exec.acc?,hz,A.count]
  change Val.mbar (MbState.fresh _) = _
  simp [Protocol.Batch.state,Protocol.Batch.arrivals,Protocol.Batch.balance,MbState.fresh]

include A in
theorem projects
    (guard : ∀ {w n i a}, L.Post w (n+1) i a → L.Pull G (L.Ask w (n+1)) a)
    (valid : ∀ w n, (L.batch w n).Balanced (L.kind w) n)
    (label : ∀ {w n i k j a}, L.Post w n i a → L.Post w k j a → n = k ∧ i = j) :
    L.Projects G := by
  refine ⟨?_,?_,fun p => (A.pay p).1,fun q => (A.test q).1,guard,valid,label⟩
  · apply v.index.part.events.finite_noninitial.subset
    rintro e ⟨w,action⟩ ⟨l,a,init⟩
    have obj := (A.on_word action).1
    simp [Exec.obj,Exec.acc?,init] at obj
  rintro w ⟨e,action⟩
  obtain ⟨z,hw,value,fp⟩ := A.object_at (w := w) ⟨e,A.on_word action⟩
  refine ⟨z,hw,value,fun n _ q l => ?_⟩
  rw [Exec.In,Exec.In,fp,(A.on_word (.inr ⟨n,q⟩)).2]

end Account
end Lachesis.Gemm
