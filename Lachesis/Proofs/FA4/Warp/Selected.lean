import Proofs.Kit.StepFacts
import Proofs.FA4.Warp.ProgressPoints
import Proofs.FA4.Protocol.Points

/-! # The election between a warp's parity waits and an elected send

The two PC tables are checked against all the roles. Only the position of
the election is used, so each contribution needs no separate progress proof.
-/

namespace Lachesis.FA4.WarpPoints

open Lachesis.Front Lachesis.Warp Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {D : E → Prop}

/-- Pairs of send and preceding elect.sync PCs. -/
def elections : List (Nat × Nat) :=
  [(302,298),(315,306),(325,316),(332,328),(342,333),(352,343),
   (364,360),(375,366),(385,376),(396,392),(409,400),(419,410),
   (437,433),(452,443),(462,453),(477,473),(490,481),(500,491),(553,549),
   (677,674),(738,735),(742,739),(875,872),(917,914),(974,971),(978,975),
   (992,989),(996,993),(1049,1046),(1091,1088),(1095,1092),
   (2394,2390),(3308,3304)]

private def waits : List Nat :=
  [197,210,296,297,326,327,358,359,390,391,431,432,471,472,529,538,547,548,
   607,611,678,756,757,794,810,876,906,1000,1001,1038,1050,1080,
   1175,1176,2397,2531,3309,3455,4038,4039,4398,4399,4798]

private def coveredPC (pc : Nat) : Option Site → Prop
  | some (.wait ..) => pc ∈ waits
  | some s => s.elected → pc ∈ elections.map Prod.fst
  | none => True

private theorem entry (t : Nat) (w : Bool) (pc : Nat) :
    coveredPC pc (Site.entry t w pc) := by
  unfold Site.entry; dsimp only
  split <;> (try split_ifs) <;> simp [coveredPC,Site.elected]

private theorem drain (n k t : Nat) (w : Bool) (pc : Nat) :
    coveredPC pc (Site.drain n k t w pc) := by
  unfold Site.drain; dsimp only
  split <;> (try split_ifs) <;> simp [coveredPC,Site.elected,-List.mem_map] <;> decide

private theorem loader (k i j : Nat) (w : Bool) (pc : Nat) :
    coveredPC pc (Site.loader k i j w pc) := by
  unfold Site.loader; dsimp only
  split <;> (try split_ifs) <;> simp [coveredPC,Site.elected,-List.mem_map] <;> decide

private theorem mma (k i j : Nat) (w : Bool) (pc : Nat) :
    coveredPC pc (Site.mma k i j w pc) := by
  unfold Site.mma; dsimp only
  split <;> (try split_ifs) <;> simp [coveredPC,Site.elected,-List.mem_map] <;> decide

private theorem softmax (k i j t : Nat) (ht : t < 256) (w : Bool) (pc : Nat) :
    coveredPC pc (Site.softmax k i j t w pc) := by
  have h1 : 96 + 8*(t/128) ≠ 112 := by omega
  have h2 : 96 + 8*(t/128) ≠ 120 := by omega
  unfold Site.softmax; dsimp only
  split <;> (try split_ifs) <;> simp [coveredPC,Site.elected,-List.mem_map,h1,h2] <;> (try intro) <;> decide

private theorem correction (k i j t : Nat) (pc : Nat) :
    coveredPC pc (Site.correction k i j t pc) := by
  unfold Site.correction; dsimp only
  split <;> simp [coveredPC,Site.elected] <;> decide

private theorem epilogue (i t : Nat) (pc : Nat) :
    coveredPC pc (Site.epilogue i t pc) := by
  unfold Site.epilogue
  split <;> simp [coveredPC,Site.elected] <;> decide

private theorem coverage {t p s} (hl : Label f t p s) : coveredPC p.pc (some s) := by
  rw [← show _ = some s from hl]
  unfold siteAt Site.tile
  split_ifs <;> first
    | exact entry .. | exact drain .. | exact loader .. | exact mma ..
    | exact softmax _ _ _ _ (by assumption) _ _
    | exact correction .. | exact epilogue .. | trivial

private theorem peers_wait {t u : Thread ℓ} {q b m} (h : Label f u q (.wait b m))
    (hu : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32) : Label f t q (.wait b m) := by
  have h₁ : (u.2.val < 256) = (t.2.val < 256) := by apply propext; omega
  have h₂ : (u.2.val < 384) = (t.2.val < 384) := by apply propext; omega
  have h₃ : (u.2.val < 416) = (t.2.val < 416) := by apply propext; omega
  have h₄ : (u.2.val < 448) = (t.2.val < 448) := by apply propext; omega
  have h₅ : (u.2.val < 480) = (t.2.val < 480) := by apply propext; omega
  have hg : u.2.val/128 = t.2.val/128 := by omega
  simp only [Label,hu,siteAt,Site.tile,h₁,h₂,h₃,h₄,h₅] at h ⊢
  split_ifs at * <;> first
    | simp only [Site.entry] at h ⊢
    | simp only [Site.loader] at h ⊢
    | simp only [Site.mma] at h ⊢
    | simp only [Site.softmax] at h ⊢
    | simp only [Site.correction] at h ⊢
    | simp only [Site.epilogue] at h ⊢
    | simp only [Site.drain] at h ⊢
  all_goals
    split at h <;> first | (split at h <;> cases h) | cases h
  all_goals simp [*]
  all_goals omega

/-- No edge jumps into the open interval between a call to elect and
the send it guards, or directly to that send. -/
private theorem straight (hd : decodeKernelText text = .ok d) {pc e v g z y}
    (he : (pc,e) ∈ elections) (hz : d.body[v]? = some (g,z)) (hy : y ∈ succs v g z)
    (hlo : e < y) (hhi : y ≤ pc) : y = v + 1 := by
  have h : (decodeKernelText text).toOption.map (fun d => d.body.zipIdx.all fun u =>
      (succs u.2 u.1.1 u.1.2).all fun y =>
        y == u.2 + 1 || elections.all (fun p => decide (y ≤ p.2 ∨ p.1 < y))) = some true :=
    by native_decide
  rw [hd] at h
  replace h := List.all_eq_true.mp (Option.some.inj h) _ (List.mk_mem_zipIdx_iff_getElem?.mpr hz)
  replace h := List.all_eq_true.mp h y hy
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact beq_iff_eq.mp h
  · have h' : y ≤ e ∨ pc < y := of_decide_eq_true (List.all_eq_true.mp h _ he)
    omega

private theorem preceding (h : ProgressPoints d f) (hd : decodeKernelText text = .ok d)
    (ht : Trace d f) {t u : Thread ℓ} {p q s b m j}
    (hl : Label f t p s) (he : s.elected) (hw : Label f u q (.wait b m))
    (hc : u.1 = t.1) (hw' : u.2.val/32 = t.2.val/32)
    (hq : q < p) (hj : j < (runs t).length) (hp : f.pos t j = p) :
    ∃ i, i < j ∧ q < f.pos t i ∧ (p.pc,(f.pos t i).pc) ∈ elections := by
  have hm : p.pc ∈ elections.map Prod.fst := by
    have h := coverage hl
    cases s <;> first | exact h he | cases he
  obtain ⟨⟨pc,e⟩,hel,hpc⟩ := List.mem_map.mp hm
  have hel : (p.pc,e) ∈ elections := hpc ▸ hel
  have hi : ∀ x ∈ elections, x.2 < x.1 ∧ ∀ y ∈ waits, y < x.2 ∨ x.1 < y := by native_decide
  have hlo : e < p.pc := (hi _ hel).1
  have hqpc : q.pc < e ∨ p.pc < q.pc := (hi _ hel).2 _ (coverage hw)
  obtain ⟨a,ha,hpos⟩ := (ht.prior (peers_wait hw hc hw').role).prior hj (hp.symm ▸ hq)
  obtain ⟨x,hx,_⟩ := h.tapes t
  suffices H : ∀ z, a < z → z < (runs t).length → e < (f.pos t z).pc → (f.pos t z).pc ≤ p.pc →
      ∃ i, i < z ∧ q < f.pos t i ∧ (p.pc,(f.pos t i).pc) ∈ elections from
    H j ha hj (hp.symm ▸ hlo) (by rw [hp])
  intro z
  induction z with
  | zero => intros; omega
  | succ z ih =>
    intro haz hz hlow hhigh
    have hz' := Nat.lt_of_succ_lt hz
    obtain ⟨_,g,w,hcode,hf⟩ := stepFacts (x.step (List.getElem?_eq_getElem hz'))
    rw [env_code,hx hz'] at hcode
    have hs : (f.pos t (z+1)).pc ∈ succs (f.pos t z).pc g w := by
      rcases nextPc_mem (hf.pc (x.fault_free hz)) with hm | hm
      · rwa [hx hz',hx hz] at hm
      obtain ⟨_,_,_,hc,_⟩ := stepFacts (x.step (List.getElem?_eq_getElem hz))
      rw [hm,List.getElem?_eq_none (by omega)] at hc
      cases hc
    have hy := straight hd hel hcode hs hlow hhigh
    have hlt : a < z := by
      by_contra hn
      obtain rfl : a = z := by omega
      rw [hpos] at hy
      omega
    rcases (show e ≤ (f.pos t z).pc by omega).eq_or_lt with heq | heq
    · exact ⟨z,Nat.lt_succ_self _,hpos ▸ f.mono hz' hlt,heq ▸ hel⟩
    · obtain ⟨i,hi,hq,he⟩ := ih hlt hz' heq (by omega)
      exact ⟨i,by omega,hq,he⟩

private theorem election (h : ProgressPoints d f) (hd : decodeKernelText text = .ok d)
    {t : Thread ℓ} {p i} (hi : i+1 < (runs t).length) (he : (p,(f.pos t i).pc) ∈ elections) :
    Meeting d (f.pos t i).pc ∧ ¬optional (f.pos t i).pc ∧
    ∃ s x mt, (runs t)[i]? = some ⟨syncEvs (ℓ.env d t.1 t.2) s x false mt, []⟩ := by
  have hsite : (decodeKernelText text).toOption.map (fun d => elections.all fun a =>
      !decide (optional a.2) && (d.body[a.2]?).any fun l => l.1.isNone && isElect l.2) = some true :=
    by native_decide
  rw [hd] at hsite
  have hi' := Nat.lt_of_succ_lt hi
  obtain ⟨x,hx,_⟩ := h.tapes t
  have hr := List.getElem?_eq_getElem hi'
  have hv := x.step hr
  obtain ⟨_,g,z,hz,_⟩ := stepFacts hv
  have hc := hz
  rw [env_code,hx hi'] at hc
  replace hsite := List.all_eq_true.mp (Option.some.inj hsite) _ he
  simp [hc] at hsite
  obtain ⟨ho,rfl,helect⟩ := hsite
  obtain ⟨a,b,m,rfl⟩ : ∃ a b m, z = .elect a b m := by cases z <;> simp [isElect] at helect ⊢
  refine ⟨by simp [Meeting,hc,Instr.mask],ho,?_⟩
  unfold Valid at hv
  rw [hz] at hv
  rcases post_of_step hv with ⟨_,⟨mt,n⟩,h⟩ | ⟨hg,_⟩
  · have hf := x.fault_free hi
    simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := h
    split at h
    · exact ⟨x.st i,n,mt,by rw [hr,← (Prod.mk.inj h).1,List.append_nil]; rfl⟩
    · have ht : true = false := (congrArg TState.fault (Prod.mk.inj h).2).trans hf
      cases ht
  · cases hg

/-- If the wait has returned, all earlier events of all participants must
be present in the done set. An arrival is a read-modify-write. -/
theorem grant_before {S : Nat → Prop} (h : WarpPoints d f S)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    {t u : Thread ℓ} {i k c w m : Nat} {b : E} {sem v}
    (hb : G.ev b = .own t (t,i) k (.acc ⟨[.meet c w m], .read sem (.wait (.reached 32)) v⟩))
    (hD : D b) (hs : S (f.pos t i).pc) (hu : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) :
    f.reached u (f.pos t i) ∧
    ∀ {p j a}, At f G u p j a → p < f.pos t i → D a := by
  obtain ⟨j, a, k', s, x, hj, he, hA, ha⟩ := h.grant hd hc hr hP hx hh hb hD hs hu hw
  refine ⟨⟨j,hj,he⟩,?_⟩
  intro p l q hq hp
  have hpo := hq.po hx.upTo (show At f G u (f.pos t i) k' a from ⟨_,_,hj,he,ha⟩) hp
  exact hx.before hh _ _ hA hpo

private theorem send_effect (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D) (ht : Trace d f)
    {t p s a} (hl : Label f t p s) (he : s.elected) (ha : SendAt f G t p s a) (hD : D a) :
    ∃ b, At f G t p 0 b ∧ D b := by
  cases s <;> try cases he
  all_goals first
    | (obtain ⟨b,hb,hi,_⟩ := ha
       exact ⟨b,hb,hh.issuer hi hD⟩)
    | (refine ⟨a,?_,hD⟩
       obtain ⟨i,x,hi,rfl,hx'⟩ := ha
       obtain ⟨i',j,r,he',hr',hstage⟩ := hx.upTo.own_at hx'
       cases he'
       have hrec := ht.records hr'
       rw [hl.role] at hrec
       obtain ⟨v,rfl⟩ := hrec
       cases j <;> simp at hstage
       exact ⟨i,x,hi,rfl,hx'⟩)

theorem elected_prior (h : ProgressPoints d f)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D) (ht : Trace d f) : ElectedPrior f G D := by
  intro t u p q s b m a hl he ha hD hu hw hqp hlq
  obtain ⟨z,hz,hZ⟩ := send_effect hx hh ht hl he ha hD
  obtain ⟨j,hj,hpos⟩ := hz.reached
  obtain ⟨i,hij,hqe,hel⟩ := preceding h hd ht hl he hlq hu hw hqp hj hpos
  have hi := lt_trans hij hj
  have hep : f.pos t i < p := hpos ▸ f.mono hj hij
  obtain ⟨hmeet,hopt,σ,x,mt,hri⟩ := election h hd (by omega) hel
  have hpeers : (ℓ.env d t.1 t.2).peers = 32 := peers (d := d) (full_warps hd hc) t
  have ho : ownAt runs t i 1 0 = some (.acc ⟨[.meet t.1 (t.2.val/32) σ.meets],
      .read .weak (.wait (.reached 32)) mt.2.2⟩) := by
    simp only [ownAt,hri,Option.bind_some,syncEvs,hpeers]
    rfl
  obtain ⟨y,hy⟩ := hx.own_event ho
  have hy' : At f G t (f.pos t i) 1 y := ⟨_,_,hi,rfl,hy⟩
  have hY := hx.before hh _ _ hZ (hy'.po hx.upTo hz hep)
  obtain ⟨hrp,hall⟩ := (h.required hd).grant_before hd hc hr hP hx hh hy hY ⟨hmeet,hopt⟩ hu hw
  obtain ⟨i',r',hri',hp',hrec'⟩ := ht.record (prior_reached (ht.prior hlq.role) hrp hqe) hlq
  obtain ⟨v,w,rfl⟩ := hrec'
  have ho' : ownAt runs u i' 1 0 = some (.acc ⟨mbFp u.1.val b,.read (.strong .acquire .cta)
      (.wait (.parity (((m+1)%2) == 1))) w⟩) := by rw [ownAt,hri']; rfl
  obtain ⟨q',hq'⟩ := hx.own_event ho'
  have hat : At f G u q 1 q' := ⟨_,_,(List.getElem?_eq_some_iff.mp hri').1,hp',hq'⟩
  exact ⟨q',hat,hall hat hqe⟩

end Lachesis.FA4.WarpPoints
