import Proofs.Snapshot.Fp4Gemm.RingEvents
import Proofs.Snapshot.Fp4Gemm.LedgerSeed
import Proofs.Snapshot.Fp4Gemm.Sound
import Proofs.Snapshot.Fp4Gemm.Static.Refilled

/-! # The input ring is settled

The loads of step `N` fill stage `N % 5` in both CTAs of a pair; the MMA warp of the first reads it in that step. Three orders
make every pair of accesses of one byte ordered as their steps are:

* a fill comes before a read of its step or a later one (`Fill.used`): the MMA warp waited for the fill's signal and then
  passed its after-fence;
* a read comes before a later fill (`Used.filled`): the commit at the step's end reports the read, and the loader waited for it;
* a fill comes before a later fill (`Fill.filled`): its signal reached the MMA warp, which passed a release fence before that
  commit. The loader of the first CTA synchronizes with the fence of CTA scope. The other CTA's loader is out of its scope, but
  what it filled lies in the first CTA, whose shared memory the restricted fence releases to the cluster.

So the steps are the rounds of a byte (`ring_refilled`): nothing races there, and a read takes what its own step's load wrote (`Used.source`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t t' : Thread ℓ}
  {p p' : Spot} {N N' q q' u o m m' k n : Nat} {r r' : StepOut Loc} {x y i i' s w e : E}

/-! ## Waits and fences -/

/-- **What a thread paid for an earlier lap was carried to a returned wait.** -/
theorem carried_by (W : Whole T) {w : Word} {z : Seat} (real : w.Real ℓ) (asks : Asks ℓ w n t p) (a : Did T t p m r) (hq : v.name y = .own t m 1 0)
    (lt : k < n) (hs : z ∈ due w) {ref : Ref} (pay : Pays ℓ w k z t' p' ref) (win : p'.pc ∈ single → wins t') :
    ∃ m' r' e, Did T t' p' m' r' ∧ v.name e = ref.name t' m' ∧ Carries G e y := by
  obtain ⟨t₂,p₂,ref₂,m₂,r₂,e,pay₂,D₂,name,path⟩ := handed W real asks a hq lt hs
  obtain ⟨rfl,rfl,cta,warp,who⟩ := pay.one hs pay₂
  have same : t' = t₂ := by
    rcases who with line | eq
    · exact T.picks.one _ _ cta warp (win line) (D₂.won rfl line)
    · exact eq
  subst same; exact ⟨_,_,_,D₂,name,path⟩

theorem step_eq (N : Nat) : N / steps ℓ * steps ℓ + N % steps ℓ = N := Nat.div_add_mod' _ _

/-- The fences of the MMA warp after its wait for a stage. -/
def gates : List (Nat × Fence) := [(465,.thread .release .cta),(466,.restricted (.sharedCta false)),(467,.tcAfter)]

/-- **Before it uses a stage the MMA warp waited for it to be full, and passed its fences.** -/
theorem Did.gated (W : Whole T) (D : Did T t (inStep ℓ N q) m r) (late : 467 < q) (w4 : kind t = 4) (r0 : rank t = 0) (lt : N < turns ℓ (pair t) * steps ℓ) :
    ∃ m' r' w odd y, Did T t (inStep ℓ N 464) m' r' ∧ v.name w = .own t m' 1 0 ∧
      G.ev w = .own t (t,m') 1 (.acc ⟨bytes t.1.val (full' (N % 5)) 8,.read (.strong .acquire .cta) (.wait (.parity odd)) y⟩) ∧
      ∀ a ∈ gates, ∃ k f, G.ev f = .own t (t,k) 0 (.fence a.2) ∧ G.po w f ∧ ∀ e k' z, G.ev e = .own t (t,m) k' z → G.po f e := by
  have hx := v.index.part.events
  have made {q : Nat} (line : q ∈ ringLines) (in_ : q ∈ [464,465,466,467]) : Made t (wins t) (inStep ℓ N q) :=
    (made_ring T.host line).mpr ⟨N,lt,rfl,.inr ⟨w4,r0,.inl in_⟩⟩
  obtain ⟨m',r',_,D'⟩ := D.before (made (q := 464) (by decide) (by decide)) (step_lt (.inr ⟨rfl,by omega⟩))
  obtain ⟨w,odd,y,name,ev⟩ := D'.wait W (o := .acquire) (sc := .cta) (d := 429) (off := full' (N % 5)) (b := N / 5 % 2) (fun x => by
    change Fp4.wait _ _ _ (place (rank t) (full' ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5))) ((N / steps ℓ * steps ℓ + N % steps ℓ) / 5 % 2) = _
    rw [step_eq]) (by unfold full'; omega) (by unfold full'; omega)
  refine ⟨m',r',w,odd,y,D',name,ev,fun a ha => ?_⟩
  have fence {q : Nat} {f : Fence} (line : q ∈ ringLines) (in_ : q ∈ [464,465,466,467]) (gt : 464 < q ∧ q ≤ 467) (call : ∀ x, callAt t (inStep ℓ N q) x = .fence f) :
      ∃ k e', G.ev e' = .own t (t,k) 0 (.fence f) ∧ G.po w e' ∧ ∀ e k' z, G.ev e = .own t (t,m) k' z → G.po e' e := by
    obtain ⟨k,rk,ltk,K⟩ := D.before (made line in_) (step_lt (.inr ⟨rfl,by omega⟩))
    obtain ⟨f,_,hf⟩ := K.fence W call
    exact ⟨k,f,hf,hx.order ev hf (.inl (D'.lt K (step_lt (.inr ⟨rfl,gt.1⟩)))),fun e k' z he => hx.order hf he (.inl ltk)⟩
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact fence (q := 465) (by decide) (by decide) (by decide) fun _ => rfl
  · exact fence (q := 466) (by decide) (by decide) (by decide) fun _ => rfl
  · exact fence (q := 467) (by decide) (by decide) (by decide) fun _ => rfl

theorem signal_cta (v : View ℓ runs G) {a : Nat} {up : Upd} {z : Val} (own : G.ev i = .own t (t,m) k (.issue op)) (ev : G.ev e = .unit i (.signal (bytes u a 8) up z)) :
    G.ctaOf e = u := by
  have := octet_home v u a
  simp only [Exec.ctaOf,Exec.thOf,ev,own,Access.signal,bytes,Dynamic.bytes,List.range_succ_eq_map,List.map_cons,List.find?_cons,Nat.add_zero,this.1,decide_true,Option.map_some,this.2,Option.getD_some]

/-! ## The three orders -/

theorem Fill.done (F : Fill T t N q m x i s) : G.CompletedBy x s := by
  obtain ⟨tx,z,ev⟩ := F.signal
  exact ⟨F.access.mem,.inl ⟨⟨i,F.unit,by rw [issueOf,ev]⟩,by simp [Exec.obj,acc?,ev,Access.signal]; rfl⟩⟩

/-- The signal of a fill is carried to the MMA warp's wait of its step or a later one. -/
theorem Fill.carried (W : Whole T) (F : Fill T t N q m x i s) (w5 : kind t = 5) (win : wins t) (D : Did T t' (inStep ℓ N' 464) m' r')
    (w4 : kind t' = 4) (r0 : rank t' = 0) (same : pair t' = pair t) (stage : N % 5 = N' % 5) (le : N ≤ N') (hw : v.name w = .own t' m' 1 0) : Carries G s w := by
  have h := T.host
  have due : (rank t,q) ∈ due (.full (pair t) (N % 5)) := by
    have all : ∀ q ∈ ships, ∀ r < 2, (r,q) ∈ Fp4.due (.full 0 0) := by decide
    exact all q F.ship _ (rank_lt t)
  have ne : q ≠ 244 := (by decide : ∀ q ∈ ships, q ≠ 244) q F.ship
  obtain ⟨m₂,r₂,e,D₂,ne',path⟩ := carried_by W (w := .full (pair t) (N % 5)) (n := N' / 5 + 1) (k := N / 5) ⟨h.pair_lt t,Nat.mod_lt _ (by decide)⟩
    ⟨w4,r0,same,_,rfl,by rw [stage,Nat.div_add_mod]⟩ D hw (Nat.lt_succ_of_le (Nat.div_le_div_right le)) due (t' := t) (p' := inStep ℓ N q) (ref := .unit 0 2)
    ⟨w5,rfl,rfl,by rw [Nat.div_add_mod],(ite_eq_right ne).symm⟩ fun _ => win
  obtain ⟨_,D₁⟩ := F.did
  obtain ⟨rfl,_⟩ := D₁.same D₂
  exact v.index.inj (ne'.trans F.name.symm) ▸ path

theorem Fill.heard (W : Whole T) (F : Fill T t N q m x i s) (w5 : kind t = 5) (win : wins t) (D : Did T t' (inStep ℓ N' 464) m' r')
    (w4 : kind t' = 4) (r0 : rank t' = 0) (same : pair t' = pair t) (stage : N % 5 = N' % 5) (le : N ≤ N') (hw : v.name w = .own t' m' 1 0) {odd : Bool} {z : Val}
    (ev : G.ev w = .own t' (t',m') 1 (.acc ⟨bytes t'.1.val (full' (N' % 5)) 8,.read (.strong .acquire .cta) (.wait (.parity odd)) z⟩)) : G.BasePath s w := by
  have home := home_even r0
  obtain ⟨tx,z',sig⟩ := F.signal
  rw [← stage,show t'.1.val = 2 * pair t by rw [← home,same]] at ev
  refine (F.carried W w5 win D w4 r0 same stage le hw).heard sig ev ?_
  rw [signal_cta v F.issue sig,own_cta v ev,← home,same]

/-- **A fill comes before a read of its step or a later one.** -/
theorem Fill.used (W : Whole T) (F : Fill T t N q m x i s) (w5 : kind t = 5) (win : wins t) (U : Used T t' N' q' m' u o y i')
    (w4 : kind t' = 4) (r0 : rank t' = 0) (lt : N' < turns ℓ (pair t') * steps ℓ) (at_ : other t = u) (stage : N % 5 = N' % 5) (le : N ≤ N') : G.Cause x y := by
  obtain ⟨_,D⟩ := U.did
  have late : 467 < q' := (by decide : ∀ q ∈ feeds, 467 < q) q' U.feed
  obtain ⟨m₁,r₁,w,odd,z,D₁,name,ev,gates⟩ := D.gated W late w4 r0 lt
  obtain ⟨_,f,hf,wf,fi⟩ := gates (467,.tcAfter) (by decide)
  obtain ⟨op,com,issue⟩ := U.issue
  have rl := rank_lt t
  have same : pair t' = pair t := by rw [← U.near.1,← at_]; unfold other; omega
  subst at_
  refine F.access.before U.access (fun e => U.reads (e ▸ F.writes.1)) (F.done.reach.path ((F.heard W w5 win D₁ w4 r0 same stage le name ev).trans
    (path_after hf wf (fi _ _ _ issue) ?_ (Exec.allocator_read ev)))) U.unit
  rw [Exec.tcgen05,issue]; cases op <;> first | rfl | cases com

/-- What a commit to an mbarrier of both CTAs tells the CTA of rank `c` of the pair. -/
theorem Did.commits {c off : Nat} (D : Did T t p m r) (call : ∀ x, callAt t p x = .commit (.imm (place (rank t) off)) (some (.imm 3))) (ho : off + 8 ≤ 228352) (al : off % 8 = 0)
    (name : v.name e = .unit t m c 0) (two : c < 2) : ∃ j z, G.ev j = .own t (t,m) 0 (.issue .commit) ∧
      G.ev e = .unit j (.signal (bytes (2 * pair t + c) off 8) (.mb 1 0) z) := by
  have run := D.took
  rw [call] at run
  obtain ⟨ws,rfl⟩ := T.host.commits ho al run
  obtain ⟨b,j,y,here,nj,ev,fp,op⟩ := D.unit name
  obtain ⟨us,hu,hj⟩ := Option.bind_eq_some_iff.mp here
  simp only [List.getElem?_map,Option.map_eq_some_iff] at hu
  obtain ⟨⟨fp',z⟩,hz,rfl⟩ := hu
  obtain ⟨hf,_⟩ := List.getElem?_zip_eq_some.mp hz
  simp only [List.map_cons,List.map_nil] at hf hj
  obtain rfl := Option.some.inj hj
  obtain rfl : fp' = bytes (2 * pair t + c) off 8 := by
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> exact (Option.some.inj hf).symm
  obtain ⟨x,hx,issue⟩ := D.ev nj
  obtain rfl : x = .issue .commit := by
    obtain ⟨_,_,e⟩ := List.mem_map.mp (List.mem_of_getElem? (show (List.map _ _)[_]? = some x from hx)); exact e.symm
  exact ⟨j,z,issue,Cells.access_signal fp op ▸ ev⟩

/-- The line of a step's commit. -/
theorem commit_call (y : Nat → Nat) : callAt t (inStep ℓ N 611) y = .commit (.imm (place (rank t) (empty' (N % 5)))) (some (.imm 3)) := by
  change Instr.commit (.imm (place (rank t) (empty' ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5)))) _ = _
  rw [step_eq]

/-- **Before it loads a stage a loader waited for the commits that freed it**: that of any earlier step of the stage. -/
theorem Fill.freed (W : Whole T) (F : Fill T t N q m x i s) (w5 : kind t = 5) (lt : N < turns ℓ (pair t) * steps ℓ) (stage : N' % 5 = N % 5) (less : N' < N) :
    ∃ t' m' r' e j w a odd y z, Did T t' (inStep ℓ N' 611) m' r' ∧ kind t' = 4 ∧ rank t' = 0 ∧ pair t' = pair t ∧ wins t' ∧
      G.ev j = .own t' (t',m') 0 (.issue .commit) ∧ G.ev e = .unit j (.signal (bytes t.1.val (empty' (N % 5)) 8) (.mb 1 0) z) ∧ Carries G e w ∧
      G.ev w = .own t (t,a) 1 (.acc ⟨bytes t.1.val (empty' (N % 5)) 8,.read (.strong .acquire .cluster) (.wait (.parity odd)) y⟩) ∧ G.po w i := by
  have h := T.host
  have own := own_eq t; have rl := rank_lt t; have pl := h.pair_lt t
  obtain ⟨_,D⟩ := F.did
  have late : 238 < q := (by decide : ∀ q ∈ ships, 238 < q) q F.ship
  obtain ⟨a,ra,lta,A⟩ := D.before ((made_ring h (p := inStep ℓ N 238) (by decide : 238 ∈ ringLines)).mpr ⟨N,lt,rfl,.inl ⟨w5,.inl rfl⟩⟩) (step_lt (.inr ⟨rfl,late⟩))
  obtain ⟨w,odd,y,name,ev⟩ := A.wait W (o := .acquire) (sc := .cluster) (d := 221) (off := empty' (N % 5)) (b := (N / 5 + 1) % 2) (fun x => by
    change wait _ _ _ (place (rank t) (empty' ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5))) (((N / steps ℓ * steps ℓ + N % steps ℓ) / 5 + 1) % 2) = _
    rw [step_eq]) (by unfold empty'; omega) (by unfold empty'; omega)
  obtain ⟨t',p',ref,m',r',e,pay,D',ne,path⟩ := handed W (w := .empty t.1.val (N % 5)) (n := N / 5) (k := N' / 5) (s := (0,611)) ⟨by omega,Nat.mod_lt _ (by decide)⟩
    ⟨w5,rfl,.inl ⟨by rw [Nat.div_add_mod]; exact lt,by rw [Nat.div_add_mod]⟩⟩ A name (by omega) (by simp [due])
  obtain ⟨w4,r0,same,rfl,rfl⟩ := pay
  have same : pair t' = pair t := by omega
  rw [← stage,Nat.div_add_mod] at D'
  have win : wins t' := D'.won (q := 611) rfl (by decide)
  obtain ⟨j,z,issue,sig⟩ := D'.commits commit_call (by unfold empty'; omega) (by unfold empty'; omega) ne (Nat.mod_lt _ (by decide))
  rw [show 2 * pair t' + t.1.val % 2 = t.1.val by rw [same]; exact own,stage] at sig
  exact ⟨t',m',r',e,j,w,a,odd,y,z,D',w4,r0,same,win,issue,sig,path,ev,v.index.part.events.order ev F.issue (.inl lta)⟩

theorem plain_issue (own : G.ev i = .own t (t,m) k (.issue .bulkMb)) : G.tcgen05 i = false := by rw [Exec.tcgen05,own]; rfl

/-- **A read comes before every later fill.** -/
theorem Used.filled (W : Whole T) (U : Used T t' N' q' m' u o y i') (w4 : kind t' = 4) (r0 : rank t' = 0) (win : wins t')
    (F : Fill T t N q m x i s) (w5 : kind t = 5) (lt : N < turns ℓ (pair t) * steps ℓ) (at_ : other t = u) (stage : N' % 5 = N % 5) (less : N' < N) : G.Cause y x := by
  obtain ⟨t₂,m₂,r₂,e,j,w,a,odd,z,g,D₂,w4',r0',same,win',issue,sig,path,ev,wi⟩ := F.freed W w5 lt stage less
  have rl := rank_lt t
  have same' : pair t' = pair t := by rw [← U.near.1,← at_]; unfold other; omega
  have one : t' = t₂ := by
    have a := home_even r0; have b := home_even r0'
    refine T.picks.one _ _ (by omega) ?_ win win'
    unfold kind at w4 w4'; split_ifs at w4 w4' <;> omega
  subst one
  obtain ⟨_,D⟩ := U.did
  obtain ⟨op,com,own⟩ := U.issue
  have before : G.po i' j := v.index.part.events.order own issue (.inl (D.lt D₂ (step_lt (.inr ⟨rfl,(by decide : ∀ q ∈ feeds, q < 611) q' U.feed⟩))))
  have done : G.CompletedBy y e := Issued.reported ⟨U.unit,by rw [asyncOp,own]⟩ U.access.mem com before (by rw [asyncOp,issue]) (by rw [issueOf,sig])
  have near : G.ctaOf e = G.ctaOf w := by rw [signal_cta v issue sig,own_cta v ev]
  subst at_
  exact U.access.before F.access (fun e => U.reads (e ▸ F.writes.1)) (done.reach.path ((path.heard sig ev near).trans
    (path_plain wi (.inl (by rw [Exec.tcgen05,ev])) (plain_issue F.issue)))) F.unit

/-- **A fill comes before every later fill.** -/
theorem Fill.filled (W : Whole T) (F' : Fill T t' N' q' m' y i' e) (w5' : kind t' = 5) (win' : wins t') (F : Fill T t N q m x i s) (w5 : kind t = 5)
    (lt : N < turns ℓ (pair t) * steps ℓ) (at_ : other t' = other t) (stage : N' % 5 = N % 5) (less : N' < N) (ne : y ≠ x) : G.Cause y x := by
  obtain ⟨t₂,m₂,r₂,e₂,j,w,a,odd,z,g,D₂,w4,r0,same,_,issue,sig,path,ev,wi⟩ := F.freed W w5 lt stage less
  have rl := rank_lt t; have rl' := rank_lt t'
  have both : pair t' = pair t ∧ rank t' = rank t := by unfold other at at_; omega
  have lt' : N' < turns ℓ (pair t₂) * steps ℓ := by rw [same]; omega
  obtain ⟨m₁,r₁,w₁,odd₁,z₁,D₁,name,ev₁,gates⟩ := D₂.gated W (by decide) w4 r0 lt'
  have heard := F'.heard W w5' win' D₁ w4 r0 (same.trans both.1.symm) rfl le_rfl name ev₁
  have hx := v.index.part.events
  have near : G.ctaOf e₂ = G.ctaOf w := by rw [signal_cta v issue sig,own_cta v ev]
  have home := home_even r0; have own := own_eq t
  have clu {f : E} {k l : Nat} {b : Ev Loc} (hf : G.ev f = .own t₂ (t₂,k) l b) : G.cluOf f = G.cluOf w := own_clu v T.host hf ev same
  have back {f : E} {k l : Nat} {b : Ev Loc} (hf : G.ev f = .own t₂ (t₂,k) l b) : G.ScopeIncludes w f := by
    rw [ScopeIncludes,scope?,acc?,ev]; exact (clu hf).symm
  have go {f : E} {k : Nat} {c : Fence} (hf : G.ev f = .own t₂ (t₂,k) 0 (.fence c)) (rel : G.rel f) (plain : G.tcgen05 f = false) (wf : G.po w₁ f)
      (fj : G.po f j) (out : G.ScopeIncludes f w) (all : G.IsRestrictedFence f → G.Restricts f y) : G.BaseCause y x :=
    relay F'.done (heard.trans (path_plain wf (.inl (by rw [Exec.tcgen05,ev₁])) plain))
      (path.passed sig ev near hf rel (by rw [asyncOp,issue]) (by decide) fj out (back hf)) ev all
      (path_plain wi (.inl (by rw [Exec.tcgen05,ev])) (plain_issue F.issue)) ⟨F.access.mem,F.unit⟩
  have base : G.BaseCause y x := by
    rcases (show rank t = 0 ∨ rank t = 1 by omega) with e0 | e0
    · obtain ⟨_,f,hf,wf,fi⟩ := gates (465,.thread .release .cta) (by decide)
      refine go hf (by rw [Exec.rel,hf]; rfl) (by rw [Exec.tcgen05,hf]) wf (fi _ _ _ issue) ?_ fun ⟨_,_,_,_,bad⟩ => by rw [hf] at bad; cases bad
      rw [ScopeIncludes,scope?,hf]
      change G.ctaOf f = G.ctaOf w
      rw [own_cta v hf,own_cta v ev]; exact (show t₂.1.val = t.1.val by omega)
    · obtain ⟨_,f,hf,wf,fi⟩ := gates (466,.restricted (.sharedCta false)) (by decide)
      refine go hf (by rw [Exec.rel,hf]; rfl) (by rw [Exec.tcgen05,hf]) wf (fi _ _ _ issue) (by rw [ScopeIncludes,scope?,hf]; exact clu hf) fun _ => ?_
      rw [Restricts,hf]
      refine ⟨.inr F'.writes.1,fun l hl => ?_⟩
      obtain ⟨_,_,rfl⟩ := F'.span l hl
      rw [(octet_home v _ _).1,(octet_home v _ _).2,own_cta v hf]
      exact ⟨rfl,show 2 * pair t' + (1 - rank t') = t₂.1.val by omega⟩
  exact .inl (base.one_proxy ne (F'.access.proxy.trans F.access.proxy.symm) (.inr (F'.access.home.trans (at_.trans F.access.home.symm))))

/-! ## The ring -/

/-- Loads of one step that reach one byte are one unit's. -/
theorem Fill.one (F : Fill T t N q m x i s) (w5 : kind t = 5) (win : wins t) (F' : Fill T t' N q' m' y i' e) (w5' : kind t' = 5) (win' : wins t')
    (hx : G.In x (octet u o)) (hy : G.In y (octet u o)) : G.SameUnit x y := by
  obtain ⟨j,hj,e₁⟩ := F.span _ hx
  obtain ⟨j',hj',e₂⟩ := F'.span _ hy
  obtain ⟨a,b⟩ := octet_inj.mp e₁; obtain ⟨a',b'⟩ := octet_inj.mp e₂
  obtain rfl := slab_one (Nat.mod_lt _ (by decide)) F.ship F'.ship hj hj' (b.symm.trans b')
  have one : t = t' := by
    have rl := rank_lt t; have rl' := rank_lt t'; have o := own_eq t; have o' := own_eq t'
    refine T.picks.one _ _ (by unfold other at a a'; omega) ?_ win win'
    unfold kind at w5 w5'; split_ifs at w5 w5' <;> omega
  subst one
  obtain ⟨_,D⟩ := F.did; obtain ⟨_,D'⟩ := F'.did
  obtain ⟨rfl,_⟩ := D.same D'
  obtain rfl := v.index.inj (F.issued.trans F'.issued.symm)
  exact ⟨_,F.unit,F'.unit⟩

/-- **Each byte that the matrix unit reads was filled in its step, before it.** -/
theorem Used.covered (W : Whole T) (U : Used T t N q m u o x i) (w4 : kind t = 4) (r0 : rank t = 0) (lt : N < turns ℓ (pair t) * steps ℓ) :
    ∃ t' q' m' y i' s, Fill T t' N q' m' y i' s ∧ kind t' = 5 ∧ wins t' ∧ other t' = u ∧ G.In y (octet u o) ∧ G.Cause y x := by
  obtain ⟨_,D⟩ := U.did
  obtain ⟨m₁,r₁,w,odd,z,D₁,name,ev,_⟩ := D.gated W ((by decide : ∀ q ∈ feeds, 467 < q) q U.feed) w4 r0 lt
  obtain ⟨line,ship,j,hj,rfl⟩ := slab_cover U.span
  have due : (1 - u % 2,line) ∈ due (.full (pair t) (N % 5)) :=
    (by decide : ∀ q ∈ ships, ∀ r < 2, (r,q) ∈ Fp4.due (.full 0 0)) line ship _ (by omega)
  obtain ⟨t',p',ref,m',r',e,pay,D',_⟩ := handed W (w := .full (pair t) (N % 5)) (n := N / 5 + 1) (k := N / 5) ⟨T.host.pair_lt t,Nat.mod_lt _ (by decide)⟩
    ⟨w4,r0,rfl,_,rfl,by rw [Nat.div_add_mod]⟩ D₁ name (Nat.lt_succ_self _) due
  obtain ⟨w5,same,side,rfl,_⟩ := pay
  rw [Nat.div_add_mod] at D'
  have win' : wins t' := D'.won (q := line) rfl ((by decide : ∀ q ∈ ships, q ∈ single) line ship)
  obtain ⟨y,i',s',F,at_⟩ := D'.covers W ship hj
  have home : other t' = u := by have := U.near.1; unfold other; dsimp only at side; omega
  rw [home] at at_
  exact ⟨t',line,m',y,i',s',F,w5,win',home,at_,F.used W w5 win' U w4 r0 lt home rfl le_rfl⟩

/-- **A byte of the input ring is refilled in every round of its stage**: the steps number its fills and its reads. -/
theorem ring_refilled (W : Whole T) (lo : 33792 ≤ o) : G.Refilled (octet u o)
    (fun N x => G.In x (octet u o) ∧ ∃ t q m i s, Fill T t N q m x i s ∧ N < turns ℓ (pair t) * steps ℓ ∧ kind t = 5 ∧ wins t)
    (fun N x => ∃ t q m i, Used T t N q m u o x i ∧ N < turns ℓ (pair t) * steps ℓ ∧ kind t = 4 ∧ rank t = 0 ∧ wins t) := by
  have five (N : Nat) : N % 5 < 5 := Nat.mod_lt _ (by decide)
  have where_ {t : Thread ℓ} {N q m : Nat} {x i s : E} (F : Fill T t N q m x i s) (at_ : G.In x (octet u o)) : other t = u ∧ Spans (N % 5) o 1 := by
    obtain ⟨j,hj,e⟩ := F.span _ at_
    obtain ⟨rfl,rfl⟩ := octet_inj.mp e
    exact ⟨rfl,slab_spans hj⟩
  exact {
    cover := fun at_ mem real => (ring_access W lo at_ mem real).imp (fun ⟨t,N,q,m,i,s,F⟩ => ⟨N,at_,t,q,m,i,s,F⟩) fun ⟨t,N,q,m,i,U⟩ => ⟨N,t,q,m,i,U⟩
    write := fun ⟨at_,_,_,_,_,_,F,_⟩ =>
      ⟨at_,(by rintro ⟨_,_,init⟩; have := F.unit; rw [issueOf,init] at this; cases this),F.writes⟩
    read := fun ⟨_,_,_,_,U,_⟩ => ⟨U.reads,by rintro ⟨_,_,_,_,_,own⟩; have := U.unit; rw [issueOf,own] at this; cases this⟩
    one := fun ⟨ax,_,_,_,_,_,F,_,w5,win⟩ ⟨ay,_,_,_,_,_,F',_,w5',win'⟩ _ => F.one w5 win F' w5' win' ax ay
    again := fun less ⟨ax,_,_,_,_,_,F,_,w5,win⟩ ⟨ay,_,_,_,_,_,F',lt,w5',_⟩ ne =>
      have ⟨hx,sx⟩ := where_ F ax; have ⟨hy,sy⟩ := where_ F' ay
      F.filled W w5 win F' w5' lt (hx.trans hy.symm) (sx.one (five _) (five _) sy) less ne
    used := fun le ⟨ax,_,_,_,_,_,F,_,w5,win⟩ ⟨_,_,_,_,U,lt,w4,r0,_⟩ =>
      have ⟨hx,sx⟩ := where_ F ax
      F.used W w5 win U w4 r0 lt hx (sx.one (five _) (five _) U.span) le
    freed := fun less ⟨_,_,_,_,U,_,w4,r0,win⟩ ⟨ay,_,_,_,_,_,F,lt,w5,_⟩ =>
      have ⟨hy,sy⟩ := where_ F ay
      U.filled W w4 r0 win F w5 lt hy (U.span.one (five _) (five _) sy) less
    filled := fun ⟨t,_,_,_,U,lt,w4,r0,_⟩ => by
      obtain ⟨t',q,m,y,i,s,F,w5,win,home,at_,_⟩ := U.covered W w4 r0 lt
      have same : pair t' = pair t := by have := U.near.1; have := rank_lt t'; unfold other at home; omega
      exact ⟨y,at_,t',q,m,i,s,F,same ▸ lt,w5,win⟩ }

/-- **What the matrix unit reads at a byte of the ring, the load of its own step wrote.** -/
theorem Used.source (W : Whole T) (U : Used T t N q m u o x i) (w4 : kind t = 4) (r0 : rank t = 0) (win : wins t) (lt : N < turns ℓ (pair t) * steps ℓ)
    (rf : G.rf w (octet u o) x) : ∃ t' q' m' i' s, Fill T t' N q' m' w i' s ∧ kind t' = 5 ∧ wins t' ∧ other t' = u := by
  obtain ⟨at_,t',q',m',i',s,F,_,w5,win'⟩ := (ring_refilled W (U.span.inside (Nat.mod_lt _ (by decide))).1).source v.admitted rf ⟨t,q,m,i,U,lt,w4,r0,win⟩
  obtain ⟨_,_,e⟩ := F.span _ at_
  exact ⟨t',q',m',i',s,F,w5,win',(octet_inj.mp e).1.symm⟩

/-- **The input ring is settled**: no byte of it races, and none is read before it is filled. -/
theorem ring_settled (W : Whole T) (lo : 33792 ≤ o) : Settled G (octet u o) :=
  ⟨(ring_refilled W lo).race,fun rf _ => (ring_refilled W lo).fed v.admitted rf⟩

end Lachesis.Fp4
