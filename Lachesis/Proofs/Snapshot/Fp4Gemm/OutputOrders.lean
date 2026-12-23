import Proofs.Snapshot.Fp4Gemm.OutputEvents
import Proofs.Snapshot.Fp4Gemm.Sound
import Proofs.Snapshot.Fp4Gemm.Static.Refilled

/-! # Orders between a stage's stores and copies

`Kept.taken`: a store of a strip comes to a copy of the same strip or a later one, through the storing lane's proxy fence and
barrier 1. `Taken.kept`: a copy has read its strip before a later strip is stored in the same stage, four strips on: the shipping
lane then waited until its group was among the completed ones, and passed a proxy fence and barrier 1. So the
strips are the rounds of a staging byte (`stage_refilled`), and a copy reads what its own strip's stores wrote (`Taken.source`). -/
namespace Lachesis.Fp4.Stage
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {s t t' : Thread ℓ} {V V' m n c c' i i' u o p q : Nat}
  {x y z g w : E} {l : Loc} {ls ld : List Loc} {r : StepOut Loc}

/-! ## A lane's own lines -/

theorem pair_of (cta : s.1.val = t.1.val) : pair s = pair t := by unfold pair; rw [cta]

/-- A lane that came to a place made its calls of an earlier strip. -/
theorem _root_.Lachesis.Fp4.Did.strip (D : Did T t (strips V' q) m r) (hV : V < 8 * turns ℓ (pair t)) (low : kind t < 4) (line : p ∈ outLines) (first : p ∈ shipping → kind t = 0)
    (lt : V < V' ∨ V = V' ∧ p < q) : ∃ m' r', Did T t (strips V p) m' r' := by
  obtain ⟨m',r',_,D'⟩ := D.before ((made_out (p := strips V p) line).mpr ⟨V,hV,rfl,low,first⟩) (strips_lt lt)
  exact ⟨m',r',D'⟩

theorem _root_.Lachesis.Fp4.Did.commit831 (W : Whole T) (D : Did T t (strips V 831) m r) : ∃ x, G.ev x = .own t (t,m) 0 (.commitGroup true) := by
  obtain ⟨rfl,_⟩ := Shape.groupCommit (show Took _ _ (.groupCommit true) _ _ from D.took)
  exact (D.own W (k := 0) (j := 0) rfl).imp fun _ => And.right

theorem _root_.Lachesis.Fp4.Did.wait832 (W : Whole T) (D : Did T t (strips V 832) m r) : ∃ x, G.ev x = .own t (t,m) 0 (.asyncWait (.groupRead 3)) := by
  obtain ⟨rfl,_⟩ := Shape.asyncWait (show Took _ _ (.asyncWait (.groupRead 3)) _ _ from D.took)
  exact (D.own W (k := 0) (j := 0) rfl).imp fun _ => And.right

/-- **Barrier 1 in strip `V`**: a lane `t` that came to a later place has seen every lane's arrival there. -/
theorem _root_.Lachesis.Fp4.Did.crossed (W : Whole T) (D : Did T t (strips V' q) m r) (hV : V < 8 * turns ℓ (pair t)) (low : kind t < 4) (low' : kind s < 4) (cta : s.1.val = t.1.val)
    {b : Nat} (hb : b = 819 ∨ b = 834) (lt : V < V' ∨ V = V' ∧ b < q) : ∃ m₁ r₁ m₂ a w ea ew, Did T s (strips V b) m₁ r₁ ∧ m₂ < m ∧ G.ev a = .own s (s,m₁) 2 (.acc ea) ∧
      G.ev w = .own t (t,m₂) 3 (.acc ew) ∧ G.tcgen05 a = false ∧ G.tcgen05 w = false ∧ G.BasePath a w := by
  have near := pair_of cta
  obtain ⟨n,hn,at_,at'⟩ : ∃ n, n < uses true t ∧ visit true t n = strips V b ∧ visit true s n = strips V b := by
    have a := visit_strip hV
    have b := visit_strip (t := s) (V := V) (by rw [near]; exact hV)
    rcases hb with rfl | rfl
    · exact ⟨2*V,by unfold uses; rw [ite_eq_left rfl]; omega,a.1,b.1⟩
    · exact ⟨2*V+1,by unfold uses; rw [ite_eq_left rfl]; omega,a.2,b.2⟩
  obtain ⟨m₂,r₂,lt₂,D₂⟩ := D.before ((visit_iff (visit_line true t n)).mpr ⟨true,low,n,hn,rfl⟩) (at_ ▸ strips_lt lt)
  obtain ⟨m₁,r₁,a,w,ea,ew,D₁,ha,hw,ta,tw,path⟩ := D₂.passed W low hn cta low'
  exact ⟨m₁,r₁,m₂,a,w,ea,ew,at' ▸ D₁,lt₂,ha,hw,ta,tw,path⟩

theorem ord (po : G.po x y) (a : G.tcgen05 x = false) (b : G.tcgen05 y = false) : G.BasePath x y := (Exec.CausalPo.ordinary po a b).base

/-! ## A store and a copy -/

theorem Taken.proxies (v : View ℓ runs G) (K : Taken T t V m g x y ls ld) : G.proxy x = .async ∧ G.obj x = false ∧ G.issueOf x = some g ∧ G.asyncOp g = some .bulkGroup ∧
    (G.operand? x).isSome ∧ G.tcgen05 g = false ∧ ∀ l, G.In x l → ∃ j < 8192, l = octet t.1 (stagedAt (V % 4) + j) := by
  obtain ⟨z,ev⟩ := K.read
  have op : G.asyncOp g = some .bulkGroup := by rw [Exec.asyncOp,K.issue]
  refine ⟨Exec.proxy_async ev rfl op rfl (fun l hl => ?_) (by simp [Op.operand?]),by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Exec.issueOf,ev],op,
    by simp [Exec.operand?,Exec.acc?,ev,Op.operand?],by rw [Exec.tcgen05,K.issue]; rfl,fun l hl => K.stage l (by rwa [Exec.In,Exec.fp,ev] at hl)⟩
  obtain ⟨j,_,rfl⟩ := K.stage l hl
  rw [(octet_home v _ _).1]; decide

theorem Kept.place (K : Kept T s V c i m x) : ∃ q r, q ∈ rows ∧ rows[c]? = some q ∧ c < 4 ∧ Did T s (strips V q) m r := by
  obtain ⟨q,r,hq,D⟩ := K.did
  exact ⟨q,r,List.mem_of_getElem? hq,hq,(List.getElem?_eq_some_iff.mp hq).1,D⟩

theorem Kept.facts (K : Kept T s V c i m x) : G.Writes x ∧ ¬G.IsInit x ∧ ¬G.IsNc x ∧ ¬G.Reads x ∧ G.proxy x = .generic ∧ G.tcgen05 x = false ∧ G.wv x ≠ .leftover ∧
    ∀ l, G.In x l ↔ ∃ j < 4, l = octet s.1 (rowAt V s.2.val c + 4*i + j) := by
  obtain ⟨n,ev⟩ := K.ev
  refine ⟨by rw [Exec.Writes,Exec.acc?,ev]; rfl,by simp [Exec.IsInit,ev],by simp [Exec.IsNc,ev],by simp [Exec.Reads,Exec.acc?,ev,Op.reads,Op.mapR],by rw [Exec.proxy,ev],
    by rw [Exec.tcgen05,ev],by simp [Exec.wv,Exec.acc?,ev,Op.mapR],fun l => ?_⟩
  rw [Exec.In,Exec.fp,ev]; exact mem_bytes

theorem rows_before {q : Nat} (h : q ∈ rows) : q < 818 := by revert q; decide

/-- The CTA's proxy fence is one of the copies' reads of its strips. -/
theorem Taken.fence (v : View ℓ runs G) (K : Taken T t V m g x y ls ld) {s : Thread ℓ} (cta : s.1.val = t.1.val) {f : E}
    (hf : G.ev f = .own s (s,k) 0 (.fence (.proxy (.sp .shared)))) : G.ProxyFence f f x := by
  obtain ⟨px,_,_,_,_,_,at_⟩ := K.proxies v
  obtain ⟨_,ev⟩ := K.read
  have own := own_cta v hf
  refine ⟨List.mem_cons_of_mem _ (List.mem_singleton.mpr ?_),?_⟩
  · rw [own,Exec.originCta,ev]; exact cta.trans (own_cta v K.issue).symm
  rw [hf]
  refine ⟨rfl,px,fun l hl => ?_⟩
  obtain ⟨j,_,rfl⟩ := at_ l hl
  exact ⟨(octet_home v _ _).1,fun _ => (octet_home v _ _).2.trans (cta.symm.trans own.symm)⟩

/-- **A stored strip reaches its copies, and those of later strips.** -/
theorem Kept.taken (W : Whole T) (K : Kept T s V c i n x) (C : Taken T t V' m g y z ls ld) (cta : s.1.val = t.1.val) (le : V ≤ V') : G.Cause x y := by
  obtain ⟨q,r,hq,_,_,D⟩ := K.place
  obtain ⟨r',D'⟩ := C.did
  have low : kind t < 4 := by have := C.first; omega
  have hV : V < 8 * turns ℓ (pair t) := by have := C.inside; omega
  obtain ⟨m₁,r₁,m₂,a,w,ea,ew,D₁,lt₂,ha,hw,ta,tw,path⟩ := D'.crossed W hV low K.low cta (.inl rfl) (by omega)
  obtain ⟨m₃,r₃,D₃⟩ := D₁.strip (V := V) (p := 818) K.inside K.low (by decide) (fun no => absurd no (by decide)) (.inr ⟨rfl,by decide⟩)
  obtain ⟨f,_,hf⟩ := D₃.fence W (o := .proxy (.sp .shared)) fun _ => rfl
  obtain ⟨_,ev⟩ := K.ev
  obtain ⟨_,_,_,_,px,tx,_,at_⟩ := K.facts
  obtain ⟨py,oy,iy,_,_,tg,_⟩ := C.proxies v
  have tf : G.tcgen05 f = false := by rw [Exec.tcgen05,hf]
  have crosses := ord (D.after D₃ (strips_lt (.inr ⟨rfl,rows_before hq⟩)) ev hf) tx tf
  have tail : G.BasePath f g := (ord (D₃.after D₁ (strips_lt (.inr ⟨rfl,by decide⟩)) hf ha) tf ta).trans
    (path.trans (ord (v.index.part.events.order hw C.issue (.inl lt₂)) tw tg))
  have ne : G.proxy x ≠ G.proxy y := by rw [px,py]; decide
  exact .inl (.cross (fun e => ne (e ▸ rfl)) crosses.reach (.inl px) (.inr (C.fence v cta hf)) (tail.trans (Exec.IssueEdge.base ⟨oy,iy⟩)))

/-- **A copy has read its strip before the stage is stored again.** -/
theorem Taken.kept (W : Whole T) (C : Taken T t V m g x y ls ld) (K : Kept T s V' c i n z) (cta : t.1.val = s.1.val) (lt : V + 4 ≤ V') : G.Cause x z := by
  obtain ⟨q,r,hq,_,_,D⟩ := K.place
  obtain ⟨r',D'⟩ := C.did
  have low : kind t < 4 := by have := C.first; omega
  have hV : V + 3 < 8 * turns ℓ (pair s) := by have := K.inside; omega
  have hV' : V + 3 < 8 * turns ℓ (pair t) := by rw [pair_of cta]; exact hV
  obtain ⟨m₁,r₁,m₂,a,w,ea,ew,D₁,lt₂,ha,hw,ta,tw,path⟩ := D.crossed W hV K.low low cta (.inr rfl) (.inl (by omega))
  obtain ⟨m₃,r₃,D₃⟩ := D₁.strip (V := V+3) (p := 833) hV' low (by decide) (fun _ => C.first) (.inr ⟨rfl,by decide⟩)
  obtain ⟨m₄,r₄,D₄⟩ := D₁.strip (V := V+3) (p := 832) hV' low (by decide) (fun _ => C.first) (.inr ⟨rfl,by decide⟩)
  obtain ⟨f,_,hf⟩ := D₃.fence W (o := .proxy (.sp .shared)) fun _ => rfl
  obtain ⟨b,hb⟩ := D₄.wait832 W
  have commit (j : Nat) (hj : j < 4) : ∃ k r e, Did T t (strips (V+j) 831) k r ∧ G.ev e = .own t (t,k) 0 (.commitGroup true) := by
    obtain ⟨k,r,D⟩ := D₁.strip (V := V+j) (p := 831) (by omega) low (by decide) (fun _ => C.first) (by omega)
    obtain ⟨e,he⟩ := D.commit831 W
    exact ⟨k,r,e,D,he⟩
  obtain ⟨_,_,e0,E0,h0⟩ := commit 0 (by decide)
  obtain ⟨_,_,e1,E1,h1⟩ := commit 1 (by decide)
  obtain ⟨_,_,e2,E2,h2⟩ := commit 2 (by decide)
  obtain ⟨_,_,e3,E3,h3⟩ := commit 3 (by decide)
  have groups : G.CommitsBetween true g b 4 := ⟨e0,D'.after E0 (strips_lt (.inr ⟨rfl,by decide⟩)) C.issue h0,⟨_,_,_,h0⟩,
    e1,E0.after E1 (strips_lt (.inl (by omega))) h0 h1,⟨_,_,_,h1⟩,e2,E1.after E2 (strips_lt (.inl (by omega))) h1 h2,⟨_,_,_,h2⟩,
    e3,E2.after E3 (strips_lt (.inl (by omega))) h2 h3,⟨_,_,_,h3⟩,E3.after D₄ (strips_lt (.inr ⟨rfl,by decide⟩)) h3 hb⟩
  obtain ⟨px,ox,ix,op,opd,_,inside⟩ := C.proxies v
  have done : G.CompletedBy x b := ⟨ox,.inr ⟨g,.bulkGroup,⟨ix,op⟩,by rw [Exec.TrackedByArm,hb]; exact ⟨rfl,groups,opd⟩⟩⟩
  obtain ⟨_,ev⟩ := K.ev
  obtain ⟨_,_,_,_,pz,tz,_,_⟩ := K.facts
  have tf : G.tcgen05 f = false := by rw [Exec.tcgen05,hf]
  have tb : G.tcgen05 b = false := by rw [Exec.tcgen05,hb]
  have first := ord (D₄.after D₃ (strips_lt (.inr ⟨rfl,by decide⟩)) hb hf) tb tf
  have tail : G.BasePath f z := (ord (D₃.after D₁ (strips_lt (.inr ⟨rfl,by decide⟩)) hf ha) tf ta).trans
    (path.trans (ord (v.index.part.events.order hw ev (.inl lt₂)) tw tz))
  have ne : G.proxy x ≠ G.proxy z := by rw [px,pz]; decide
  exact .inl (.cross (fun e => ne (e ▸ rfl)) (done.reach.path first) (.inr (.inl (C.fence v rfl hf))) (.inl pz) tail)

/-! ## The stores of a byte -/

/-- A row's byte: which lane stores it and by which word of which line. -/
theorem cell_eq {V V' a a' c c' i i' j j' : Nat} (hc : c < 4) (hc' : c' < 4) (hi : i < 4) (hi' : i' < 4) (hj : j < 4) (hj' : j' < 4) (ha : a < 128) (ha' : a' < 128)
    (e : rowAt V a c + 4*i + j = rowAt V' a' c' + 4*i' + j') : V % 4 = V' % 4 ∧ a = a' ∧ c = c' ∧ i = i' := by
  have d := chunk (tid := a) hc
  have d' := chunk (tid := a') hc'
  unfold rowAt stagedAt at e
  have : V % 4 = V' % 4 ∧ a = a' ∧ c ^^^ (a / 2 % 4) = c' ^^^ (a' / 2 % 4) ∧ i = i' := by omega
  obtain ⟨h1,rfl,h3,h4⟩ := this
  exact ⟨h1,rfl,by rw [← Nat.xor_xor_cancel_right c (a/2%4),h3,Nat.xor_xor_cancel_right],h4⟩

/-- Two stores of one byte are one lane's, at the same line and word. -/
theorem Kept.lane (h : Host ℓ) (K : Kept T s V c i m x) (K' : Kept T t V' c' i' n y) (inX : G.In x (octet u o)) (inY : G.In y (octet u o)) :
    s = t ∧ c = c' ∧ i = i' ∧ V % 4 = V' % 4 := by
  obtain ⟨_,_,_,_,_,_,_,ax⟩ := K.facts
  obtain ⟨_,_,_,_,_,_,_,ay⟩ := K'.facts
  obtain ⟨j,hj,e⟩ := (ax _).mp inX
  obtain ⟨j',hj',e'⟩ := (ay _).mp inY
  obtain ⟨a,b⟩ := octet_inj.mp e
  obtain ⟨a',b'⟩ := octet_inj.mp e'
  obtain ⟨_,_,_,_,hc,_⟩ := K.place
  obtain ⟨_,_,_,_,hc',_⟩ := K'.place
  obtain ⟨h1,h2,h3,h4⟩ := cell_eq hc hc' K.word K'.word hj hj' (low_warp h K.low) (low_warp h K'.low) (b.symm.trans b')
  exact ⟨Prod.ext (Fin.ext (a.symm.trans a')) (Fin.ext h2),h3,h4,h1⟩

/-- Stores of one byte in one strip are one event. -/
theorem Kept.one (h : Host ℓ) (K : Kept T s V c i m x) (K' : Kept T t V c' i' n y) (inX : G.In x (octet u o)) (inY : G.In y (octet u o)) : x = y := by
  obtain ⟨rfl,rfl,rfl,_⟩ := K.lane h K' inX inY
  obtain ⟨_,_,_,hq,_,D⟩ := K.place
  obtain ⟨_,_,_,hq',_,D'⟩ := K'.place
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  obtain ⟨rfl,_⟩ := D.same D'
  exact v.index.inj (K.name.trans K'.name.symm)

/-- Stores of one byte in different strips come in their order. -/
theorem Kept.after (h : Host ℓ) (K : Kept T s V c i m x) (K' : Kept T t V' c' i' n y) (inX : G.In x (octet u o)) (inY : G.In y (octet u o)) (lt : V < V') : G.Cause x y := by
  obtain ⟨rfl,_,_,_⟩ := K.lane h K' inX inY
  obtain ⟨_,_,_,_,_,D⟩ := K.place
  obtain ⟨_,_,_,_,_,D'⟩ := K'.place
  obtain ⟨_,ex⟩ := K.ev
  obtain ⟨_,ey⟩ := K'.ev
  obtain ⟨_,_,_,_,px,tx,_,_⟩ := K.facts
  obtain ⟨_,_,_,_,py,ty,_,_⟩ := K'.facts
  exact v.admitted.base_cause (ord (D.after D' (strips_lt (.inl lt)) ex ey) tx ty) px py

/-! ## What a copy reads -/

/-- **Each byte that a copy ships was stored in its strip.** -/
theorem Taken.stored (W : Whole T) (C : Taken T t V m g x y ls ld) (at_ : G.In x (octet u o)) :
    ∃ s c i n z, Kept T s V c i n z ∧ G.In z (octet u o) ∧ s.1.val = t.1.val := by
  have h := T.host
  obtain ⟨_,_,_,_,_,_,inside⟩ := C.proxies v
  obtain ⟨j,hj,e⟩ := inside _ at_
  obtain ⟨rfl,rfl⟩ := octet_inj.mp e
  have low : kind t < 4 := by have := C.first; omega
  have tid : j / 64 < ℓ.nthreads := by have := h.threads; omega
  let s : Thread ℓ := (t.1,⟨j/64,tid⟩)
  have ks : kind s < 4 := by unfold kind; change (if j/64/32 = 4 ∨ j/64/32 = 5 then j/64/32 else if j/64/32 = 0 then 0 else 1) < 4; split_ifs <;> omega
  let c := (j % 64 / 16) ^^^ (j / 64 / 2 % 4)
  have hc : c < 4 := chunk (by omega)
  have back : c ^^^ (j / 64 / 2 % 4) = j % 64 / 16 := Nat.xor_xor_cancel_right _ _
  obtain ⟨r,D⟩ := C.did
  obtain ⟨m₁,r₁,_,_,_,_,_,D₁,_⟩ := D.crossed (s := s) W C.inside low ks rfl (.inl rfl) (.inr ⟨rfl,by decide⟩)
  obtain ⟨q,hq⟩ : ∃ q, rows[c]? = some q := ⟨_,List.getElem?_eq_getElem hc⟩
  have mem := List.mem_of_getElem? hq
  have hV : V < 8 * turns ℓ (pair s) := C.inside
  obtain ⟨n,r₂,D₂⟩ := D₁.strip (V := V) (p := q) hV ks (List.mem_append_left _ mem)
    (fun no => absurd no ((by decide : ∀ q ∈ rows, q ∉ shipping) q mem)) (.inr ⟨rfl,(rows_before mem).trans (by decide)⟩)
  obtain ⟨f,rfl⟩ := D₂.stored hq
  have word : j % 16 / 4 < 4 := by omega
  obtain ⟨z,name,ev⟩ := D₂.own W (k := 0) (j := j % 16 / 4) (x := .acc ⟨bytes s.1 (rowAt V s.2.val c + 4*(j%16/4)) 4,.write .weak (f (j%16/4))⟩)
    (by simp [List.getElem?_range word])
  have K : Kept T s V c (j%16/4) n z := ⟨hV,ks,word,⟨_,_,hq,D₂⟩,name,_,ev⟩
  refine ⟨s,c,_,n,z,K,?_,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,az⟩ := K.facts
  refine (az _).mpr ⟨j%4,Nat.mod_lt _ (by decide),octet_inj.mpr ⟨rfl,?_⟩⟩
  change _ = stagedAt (V%4) + 64 * (j/64) + 16 * (c ^^^ (j / 64 / 2 % 4)) + 4*(j%16/4) + j%4
  rw [back]; omega

/-! ## The stages are settled -/

/-- The byte that a store reaches, and one that a copy reads, lie in the stage of their strip, in the CTA of their thread. -/
theorem Kept.at_ (h : Host ℓ) (K : Kept T s V c i m x) (inX : G.In x (octet u o)) : s.1.val = u ∧ stagedAt (V % 4) ≤ o ∧ o < stagedAt (V % 4) + 8192 := by
  obtain ⟨_,_,_,_,_,_,_,inside⟩ := K.facts
  obtain ⟨j,hj,e⟩ := (inside _).mp inX
  obtain ⟨_,_,_,_,hc,_⟩ := K.place
  have := rowAt_in (V := V) hc (low_warp h K.low); have := octet_inj.mp e; have := K.word; omega

theorem Taken.at_ (v : View ℓ runs G) (C : Taken T t V m g x y ls ld) (inX : G.In x (octet u o)) : t.1.val = u ∧ stagedAt (V % 4) ≤ o ∧ o < stagedAt (V % 4) + 8192 := by
  obtain ⟨_,_,_,_,_,_,inside⟩ := C.proxies v
  obtain ⟨j,hj,e⟩ := inside _ inX
  have := octet_inj.mp e; omega

/-- **A staging byte is refilled every four strips**: the strips number its stores and the copies that read it. -/
theorem stage_refilled (W : Whole T) (lo : 1024 ≤ o) (hi : o < 33792) : G.Refilled (octet u o) (fun V x => G.In x (octet u o) ∧ ∃ s c i m, Kept T s V c i m x)
    (fun V x => G.In x (octet u o) ∧ ∃ t m g y ls ld, Taken T t V m g x y ls ld) := by
  have h := T.host
  have four {V V' : Nat} (a : stagedAt (V % 4) ≤ o ∧ o < stagedAt (V % 4) + 8192) (b : stagedAt (V' % 4) ≤ o ∧ o < stagedAt (V' % 4) + 8192) (lt : V < V') : V + 4 ≤ V' := by
    unfold stagedAt at a b; omega
  exact {
    cover := fun at_ mem ni => (staged W lo hi at_ mem ni).imp (fun ⟨t,V,K⟩ => ⟨V,at_,t,K⟩) fun ⟨t,V,C⟩ => ⟨V,at_,t,C⟩
    write := fun ⟨at_,_,_,_,_,K⟩ => have ⟨wr,ni,_,rd,_,_,full,_⟩ := K.facts; ⟨at_,ni,wr,rd,full⟩
    read := fun ⟨_,_,_,_,_,_,_,C⟩ => by
      obtain ⟨_,ev⟩ := C.read
      exact ⟨by rw [Exec.Writes,Exec.acc?,ev]; simp [Op.writes],by rintro ⟨_,_,_,_,_,e⟩; rw [ev] at e; cases e⟩
    one := fun ⟨ax,_,_,_,_,K⟩ ⟨ay,_,_,_,_,K'⟩ ne => (ne (K.one h K' ax ay)).elim
    again := fun lt ⟨ax,_,_,_,_,K⟩ ⟨ay,_,_,_,_,K'⟩ _ => K.after h K' ax ay lt
    used := fun le ⟨ax,_,_,_,_,K⟩ ⟨ay,_,_,_,_,_,_,C⟩ => K.taken W C ((K.at_ h ax).1.trans (C.at_ v ay).1.symm) le
    freed := fun lt ⟨ax,_,_,_,_,_,_,C⟩ ⟨ay,_,_,_,_,K⟩ => C.kept W K ((C.at_ v ax).1.trans (K.at_ h ay).1.symm) (four (C.at_ v ax).2 (K.at_ h ay).2 lt)
    filled := fun ⟨ax,_,_,_,_,_,_,C⟩ => have ⟨s,c,i,n,z,K,az,_⟩ := C.stored W ax; ⟨z,az,s,c,i,n,K⟩ }

/-- **A copy reads what its own strip stored.** -/
theorem Taken.source (W : Whole T) (C : Taken T t V m g x y ls ld) (rf : G.rf w (octet u o) x) :
    ∃ s c i n, Kept T s V c i n w ∧ s.1.val = t.1.val := by
  have at_ := (v.admitted.wf.rf_wf _ _ _ rf).2.2.2
  have here := C.at_ v at_
  obtain ⟨aw,s,c,i,n,K⟩ := (stage_refilled W (by unfold stagedAt at here; omega) (by unfold stagedAt at here; omega)).source v.admitted rf ⟨at_,_,_,_,_,_,_,C⟩
  exact ⟨s,c,i,n,K,(K.at_ T.host aw).1.trans here.1.symm⟩

/-- **A staging byte is settled.** -/
theorem settled_stage (W : Whole T) (lo : 1024 ≤ o) (hi : o < 33792) : Settled G (octet u o) :=
  ⟨(stage_refilled W lo hi).race,fun rf _ => (stage_refilled W lo hi).fed v.admitted rf⟩

end Lachesis.Fp4.Stage
