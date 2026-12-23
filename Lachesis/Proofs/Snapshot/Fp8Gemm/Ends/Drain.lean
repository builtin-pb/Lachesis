import Proofs.Snapshot.Fp8Gemm.Ends.Control
import Proofs.Snapshot.Fp8Gemm.Moves.Rest

/-! # Every payment at the input ring's words comes before a wait of the word's CTA

The multiply that uses a tile waits for it. A returned slot is waited for by the fill eight on, or, for the last eight,
by one of the loader's eight waits after its last fill. Those waits continue the count of fills, so the input ring's
matching holds with them added. -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Reader Iterations Prologue Inputs

set_option maxRecDepth 64000

/-- A ledger with more waits. -/
def widen {W R E : Type} (L : Protocol.Trace W R E) (more : W → Nat → E → Prop) : Protocol.Trace W R E :=
  { L with Ask := fun w n q => L.Ask w n q ∨ more w n q }

theorem widen_pull {W R E : Type} {I : Ids} [I.One] {G : Exec I E} {L : Protocol.Trace W R E} {more : W → Nat → E → Prop} {Q : E → Prop} {e : E}
    (p : L.Pull G Q e) : ∀ {Q' : E → Prop}, (∀ q, Q q → Q' q) → (widen L more).Pull G Q' e := by
  induction p with
  | direct q before => exact fun map => .direct (map _ q) before
  | via _ due _ ask rest => exact fun map => .via (ask fun _ => .inl) due fun e post => rest e post map

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} (D : Done v)
  {u : Fin ℓ.nctas} {x y : Actor} {i j k m n : Nat} {t : Thread ℓ} {e q : E} {win : Nat → Nat → Fin 32}
  {r : Fin 4} {s : Fin 8} {w : Inputs.Key} {z : Seat}
local notation "T" => place h u
local notation "K" => Iterations.count ℓ

/-- The loader's `j`-th wait after its last fill asks for the slot of the fill that would be the `j`-th next. -/
def Drained (v : View h runs G) (u : Fin ℓ.nctas) (w : Inputs.Key) (n : Nat) (q : E) : Prop :=
  ∃ (r : Fin 4) (l : Fin 32) (j k : Nat), w.1 = .empty r ∧ j < 8 ∧
    Inputs.turn w.2 n = ((v.book (place h u (loader r l))).last+1)*K+j ∧ v.head (place h u (loader r l)) ((v.book (place h u (loader r l))).last+1) ≤ k ∧
    ((v.run (place h u (loader r l))).st k).pc = 649+9*j ∧ v.name q = .own (place h u (loader r l)) k 1 0

/-- It asks at that slot's word for that lap, after the slot's last fill asked for the lap before. -/
theorem Drained.query (team : Workers v u win) (ask : Drained v u w n q) :
    ∃ (t : Thread ℓ) (k : Nat), t.1.val = ℓ.clusters.cta u (Inputs.rank w.1) ∧ v.name q = .own t k 1 0 ∧
      Query (runs t) k (Inputs.location ℓ u w) (n%2 == 0) ∧ ∀ m, n = m+1 → ∃ p, Asked v u win w m p ∧ G.po p q := by
  obtain ⟨r,l,j,k,hw,hj,num,lo,pc,pos⟩ := ask
  obtain ⟨ch,s⟩ := w
  dsimp only at hw num
  subst hw
  have W := team.load _ (local_to h u (loader r l)) (loader_role r l)
  have live := v.index.record (e := q) (t := T (loader r l)) (i := k) (by rw [pos]; rfl)
  have ask := Moves.Rest.query (Moves.leaving (loader_role r l) (W.seen _ rfl rfl)) lo live.le hj pc
  rw [← num,Inputs.stage,Inputs.lap] at ask
  refine ⟨T (loader r l),k,rfl,pos,ask,fun m eq => ?_⟩
  subst eq
  have bound : Inputs.turn s m < ((v.book (T (loader r l))).last+1)*K := by
    have pos := positive h
    unfold Inputs.turn at *; omega
  obtain ⟨_,_,near,p,im⟩ := Segments.row W.track (Inputs.turn s m) (Nat.zero_le _) bound
  have last := near (by omega)
  obtain ⟨i,lt,hit⟩ := im.acquisition.complete rfl (by omega)
  have at_ : W.At Load.Part.waitAt (Inputs.turn s m) i := ⟨bound,p,im,hit⟩
  obtain ⟨a,stamp,ord⟩ := v.index.query_order pos ask (by omega) at_.wait
  exact ⟨a,.empty W (local_to h u _) (Gemm.place_rank h u _) at_ stamp,ord⟩

theorem all_matched (team : Workers v u win) : (widen (Inputs.ledger v u win) (Drained v u)).Matched G := by
  have R : Ring v u (widen (Inputs.ledger v u win) (Drained v u)) := by
    refine { ring team with source := (ring team).source, pay := (ring team).pay, ask := ?_ }
    rintro w n q (ask|ask)
    · exact ((ring team).ask ask).imp fun _ => .imp fun _ x => ⟨x.1,x.2.1,fun m eq => (x.2.2 m eq).imp fun _ p => ⟨.inl p.1,p.2⟩⟩
    obtain ⟨t,k,_,pos,ask,prev⟩ := ask.query team
    exact ⟨t,k,pos,ask,fun m eq => (prev (m+1) eq).imp fun _ p => ⟨.inl p.1,p.2⟩⟩
  exact (R.account.projects (fun p => widen_pull (guard p) fun _ => .inl) (fun w => balanced w.1) (fun a b => label a b)).matched v.admitted

section
set_option maxHeartbeats 4000000
theorem rests : ∀ j < 8, intact 644 (649+9*j) [] program.body := by
  intro j hj
  interval_cases j <;> by_reduction
end

include D

/-- A fill of any worker of the cluster is one of every worker's. -/
theorem Done.fills {d d' : Client} {t' : Thread ℓ} (role : View.assigned t' d') (here : InCluster ℓ u t')
    (small : n < ((v.book t').last+1)*K) (role' : View.assigned (T x) d) (some : ∀ x, runs (T x) ≠ []) :
    n < ((v.book (T x)).last+1)*K := by
  obtain ⟨y,rfl⟩ := place_covers h here
  rwa [← D.last role.reader role'.reader (some _)]

/-- A lane of the MMA warp that leads pair `p`. -/
def multiplier (p : Fin 2) (l : Fin 32) : Actor := ((lead p,0),l)

/-- An announced or loaded tile comes before the wait of each lane that multiplies with it. -/
theorem Done.used (team : Workers v u win) {p : Fin 2} (post : (Inputs.ledger v u win).Post (.full p,s) n z e) (some : ∀ x, runs (T x) ≠ [])
    (l : Fin 32) : ∃ k q ev, v.head (T (multiplier p l)) 0 ≤ k ∧ k < v.head (T (multiplier p l)) ((v.book (T (multiplier p l))).last+1) ∧
      k < (runs (T (multiplier p l))).length ∧ ((v.run (T (multiplier p l))).st k).pc = 900 ∧ G.ev q = .own (T (multiplier p l)) (T (multiplier p l),k) 1 ev ∧
      G.blocks q ∧ G.Before e q := by
  generalize hx : multiplier p l = x
  have role : View.assigned (T x) .mma := Accum.role_mma (by rw [← hx]; rfl)
  have W := team.multiply _ (local_to h u x) role (by rw [Gemm.place_rank,← hx]; simp [multiplier,lead])
  have bound : Inputs.turn s n < ((v.book (T x)).last+1)*K := by
    have mark : Paid v u win (Inputs.turn s n) (.full p) z e := post.2
    cases mark with
    | arm w who visit _ => exact D.fills w.role who.cluster visit.1 role some
    | copy w who visit _ => exact D.fills w.role who.cluster visit.1 role some
  obtain ⟨low,_,near,im⟩ := Segments.row W.track (Inputs.turn s n) (Nat.zero_le _) bound
  have closed := D.closed role (some _)
  have last := near (by omega)
  obtain ⟨k,lt,hit⟩ := im.acquisition.complete rfl (by omega)
  have at_ : W.At 900 (Inputs.turn s n) k := ⟨hit,bound⟩
  obtain ⟨q,ev,pos,hq,blocks⟩ := D.queried (by omega) at_.wait
  have ask : (Inputs.ledger v u win).Ask (.full p,s) (n+1) q := .full W (local_to h u x) (by rw [Gemm.place_rank h u x,← hx]; rfl) at_ pos
  obtain ⟨le,all⟩ := (matched team).acquired ask
  obtain ⟨e',post',car⟩ := all n (by omega) z post.1
  obtain rfl := (Inputs.ledger v u win).unique post.2 post'.2
  exact ⟨k,q,ev,low.trans hit.lo,lt.trans last,by omega,hit.pc,hq,blocks,car.before⟩

/-- **An announced or loaded tile, and a returned slot, come before a wait of the word's CTA.** -/
theorem Done.tile (team : Workers v u win) (post : (Inputs.ledger v u win).Post w n z e) (some : runs t ≠ [])
    (same : InCluster ℓ u t) : Seen G (ℓ.clusters.cta u (Inputs.rank w.1)) e := by
  have some' := D.peers same some
  have M := all_matched team
  obtain ⟨ch,s⟩ := w
  cases ch with
  | full p =>
    obtain ⟨k,q,ev,_,_,_,_,hq,blocks,before⟩ := D.used team post some' 0
    exact ⟨q,_,_,_,_,hq,blocks,rfl,before⟩
  | empty r =>
    let x : Actor := loader r 0
    have role : View.assigned (T x) .loader := loader_role r 0
    have W := team.load _ (local_to h u x) role
    have bound : Inputs.turn s n < ((v.book (T x)).last+1)*K := by
      have mark : Paid v u win (Inputs.turn s n) (.empty r) z e := post.2
      cases mark with
      | release w who visit _ => exact D.fills w.role who.cluster visit.bound role some'
    have closed := D.closed role (some' _)
    by_cases inside : Inputs.turn s (n+1) < ((v.book (T x)).last+1)*K
    · obtain ⟨_,_,near,p,im⟩ := Segments.row W.track (Inputs.turn s (n+1)) (Nat.zero_le _) inside
      have last := near (by omega)
      obtain ⟨k,lt,hit⟩ := im.acquisition.complete rfl (by omega)
      have at_ : W.At Load.Part.waitAt (Inputs.turn s (n+1)) k := ⟨inside,p,im,hit⟩
      exact D.heard M (w := (.empty r,s)) post (by omega) at_.wait
        (fun _ pos => .inl (.empty W (local_to h u x) (Gemm.place_rank h u x) at_ pos)) (Nat.lt_succ_self n)
    obtain ⟨j,hj,eq⟩ : ∃ j < 8, Inputs.turn s (n+1) = ((v.book (T x)).last+1)*K+j :=
      ⟨Inputs.turn s (n+1)-((v.book (T x)).last+1)*K,by unfold Inputs.turn at *; omega,by omega⟩
    obtain ⟨k,lo,live,pc⟩ := D.pass (some' _) closed (D.left role (some' _)) (rests j hj) (by omega)
    exact D.heard M (w := (.empty r,s)) post live (Moves.Rest.query (Moves.leaving role (W.seen _ rfl rfl)) lo live.le hj pc)
      (fun _ pos => .inr ⟨r,0,j,k,rfl,hj,eq,lo,pc,pos⟩) (Nat.lt_succ_self n)

end Lachesis.Gemm.Ends
