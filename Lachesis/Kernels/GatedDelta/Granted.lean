import Kernels.GatedDelta.Bounded

/-! # Tensor Memory is taken once and given back once

An access of a cell is a use that a cue names, or it is the first lane's when it takes Tensor Memory or gives it back. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol Paths Ledger
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {i i' : Nat} {e e' : H.E} {l : Loc} {c : Nat} {b b' : Beat}

/-- The first lane's access of all cells of the block: it takes them, or it gives them back. -/
structure Scene.Books.Moves (K : σ.Books) (b : Beat) (e : H.E) (t : Thread k) (i : Nat) : Prop where
  which : b = .take ∨ b = .free
  lane : ln t = 0
  warp : wp t = 4
  acts : ∃ x, K.L.At t i x ∧ K.L.Special t i x b
  ev : ∃ n v, H.X.ev e = .own t (t,i) (if b = .take then 3 else 2) (.acc ⟨rectangle t.1 0 128 512,.rmw .weak (if b = .take then .alloc n 16 else .dealloc 0 0 16) none v⟩)
  name : Protocol.name H e = .own t i (if b = .take then 3 else 2) (if b = .take then 0 else 1)

/-- What is in a record of the first lane's when it takes or gives back is that. -/
theorem Scene.Books.moves (K : σ.Books) {x : Tree.Item} (hx : K.L.At t i x) (sp : K.L.Special t i x b) (which : b = .take ∨ b = .free) (lane : ln t = 0) : ∃ e, K.Moves b e t i := by
  have w := (sp.step (due_pools k) hx (by rcases which with rfl | rfl <;> rfl)).1
  obtain ⟨_,_,u,-,r⟩ := sp.recd
  obtain ⟨n,v,h⟩ : ∃ n v, ownAt H.runs t i (if b = .take then 3 else 2) (if b = .take then 0 else 1) =
      some (.acc ⟨rectangle t.1 0 128 512,.rmw .weak (if b = .take then .alloc n 16 else .dealloc 0 0 16) none v⟩) := by
    rw [ownAt,hx.runs,r]
    rcases which with rfl | rfl <;> simp only [Beat.tail,Tree.allocTail,lane,ite_true]
    · exact ⟨_,_,rfl⟩
    · exact ⟨0,_,rfl⟩
  obtain ⟨f,hf⟩ := σ.here h
  refine ⟨f,which,lane,w,⟨x,hx,sp⟩,⟨n,v,hf⟩,?_⟩
  obtain ⟨_,j,x',e1,hx',hy,hn⟩ := K.L.own hf
  obtain rfl := (Prod.mk.inj e1).2
  obtain rfl : x = x' := by
    have h1 := hx.mark (fun _ _ _ _ _ hy => σ.here hy); have h2 := hx'.mark (fun _ _ _ _ _ hy => σ.here hy)
    exact Option.some.inj (Option.some.inj (h1.2.1.symm.trans h2.2.1))
  rw [hn]
  congr 1
  rw [r] at hy
  rcases which with rfl | rfl <;> simp only [Beat.tail,Tree.allocTail,lane,ite_true] at hy ⊢
  · rcases j with _ | j <;> simp [Tree.met] at hy ⊢
  · rcases j with _ | _ | j <;> simp [Tree.met] at hy ⊢
    have : Loc.cell t.1 0 0 ∈ rectangle t.1 0 128 512 := mem_rectangle.2 ⟨0,by decide,0,by decide,rfl⟩
    rw [← hy.1] at this; simp at this

theorem usual_map {R R' : Type} {p : Perf} (f : R → R') (op : _root_.Lachesis.Op R p) : GatedDelta.usual (op.mapR f) = GatedDelta.usual op := by
  cases op with
  | read s u => cases s <;> cases u <;> rfl
  | write s => cases s <;> rfl
  | _ => rfl

/-- A touch is ordinary if its access is. -/
theorem Touches.plain {rc : Rec} {τ : Touch} (Q : Touches H e t i rc τ) (us : ∀ op ∈ H.X.acc? e, GatedDelta.usual op.2 = true) : τ.usual = true := by
  have := Protocol.names H e
  rcases Q.stands with ⟨p,j,a,h,ha,rfl⟩ | ⟨u,j,a,h,ha,rfl⟩ <;> rw [h] at this
  · have hy : ownAt H.runs t i p j = some (.acc a) := by simpa [ownAt,Q.here] using ha
    simp only [Prog.evAt,hy,Option.map_some,Option.some.injEq] at this
    cases he : H.X.ev e <;> rw [he] at this <;> simp only [Event.mapE,Event.own.injEq,reduceCtorEq] at this
    obtain ⟨-,-,-,rfl⟩ := this
    exact (usual_map _ _).symm.trans (us _ (by simp only [Exec.acc?,he]; rfl))
  · simp only [Prog.evAt,Q.here,Option.bind_some,ha,Option.map_some,Option.some.injEq] at this
    cases he : H.X.ev e <;> rw [he] at this <;> simp only [Event.mapE,Event.unit.injEq,reduceCtorEq] at this
    obtain ⟨-,this⟩ := this
    have key := congrArg (fun a : Access _ _ _ => GatedDelta.usual a.op) this
    simp only [usual_map] at key
    rw [show GatedDelta.usual a.op = _ from key]
    exact us _ (by simp only [Exec.acc?,he]; rfl)

/-- **An access of a cell** is a cue's, or the first lane's. -/
theorem Scene.Books.at_cell (K : σ.Books) {r o : Nat} (hl : H.X.In e (.cell c r o)) (hi : ¬H.X.IsInit e) :
    (∃ t i n c' u, σ.Uses e (.cell c r o) t i n c' u ∧ u.alloc = false) ∨ ∃ b t i, K.Moves b e t i ∧ (t.1 : Nat) = c := by
  -- an ordinary access is a cue's
  have usual (us : ∃ op, H.X.acc? e = some op ∧ GatedDelta.usual op.2 = true) : ∃ t i n c' u, σ.Uses e (.cell c r o) t i n c' u ∧ u.alloc = false := by
    obtain ⟨op,hop,us⟩ := us
    obtain ⟨t,i,rc,τ,Q⟩ := touch hi (acc_mem (op := op) hop).2
    obtain ⟨⟨i',n',c'⟩,x,u,A,hu,name,rfl⟩ := σ.names Q hl trivial
    refine ⟨t,i',n',c',u,⟨hu,⟨_,_,_,_,A,Q,name⟩,hl⟩,?_⟩
    have := name.1
    rw [Q.plain (by rw [hop]; rintro _ ⟨⟩; exact us)] at this
    simpa using this.symm
  have ordinary {p : Perf} {R : Type} {t : Thread k} {op : _root_.Lachesis.Op R p} {fp : List Loc} (m : mild op = true) (as_ : Aside t op fp) (hl : .cell c r o ∈ fp) : GatedDelta.usual op = true := by
    have one : (op.reads && op.writes) = false := as_.elim (·.1) fun h => by obtain ⟨_,_,e⟩ := h.heap hl; cases e
    cases op with
    | rmw => cases one
    | read s u => cases s <;> cases u <;> first | rfl | cases m
    | write s => cases s <;> first | rfl | cases m
    | copy => rfl
    | _ => cases m
  have no {c' o' : Nat} (h : Loc.cell c r o ∈ mb c' o') : False := by obtain ⟨_, _, h⟩ := mb_mem.1 h; cases h
  obtain ⟨t,i,x,hx,kind⟩ := K.L.kind hi
  cases kind with
  | own ev is =>
    rename_i y
    rw [Exec.In,Exec.fp,ev] at hl
    cases y with
    | acc a => exact .inl (usual ⟨_,by simp only [Exec.acc?,ev]; rfl,by exact (GatedDelta.usual_map _ _).trans (ordinary is.1 is.2 hl)⟩)
    | meet => exact is.elim
    | _ => simp [Ev.fp] at hl
  | unit ev from_ is => rw [Exec.In,Exec.fp,ev] at hl; exact .inl (usual ⟨_,by simp only [Exec.acc?,ev]; rfl,ordinary is.1 is.2 hl⟩)
  | meet ev is =>
    rw [Exec.In,Exec.fp,ev] at hl
    obtain ⟨_,⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩⟩ := is <;> simp [Ev.fp] at hl
  | handle _ _ _ ev => rw [Exec.In,Exec.fp,ev] at hl; obtain ⟨_,-,e⟩ := List.mem_map.1 hl; cases e
  | seed _ ev => rw [Exec.In,Exec.fp,ev] at hl; exact (no hl).elim
  | test tick hn => obtain ⟨_,ev⟩ := (hx.record tick).test hn; rw [Exec.In,Exec.fp,ev] at hl; exact (no hl).elim
  | mark tick hn => rw [Exec.In,Paths.Ledger.fp_mark (hx.record tick) hn] at hl; exact (no hl).elim
  | @tail b p y is ev at_ =>
    obtain ⟨j,v,hy,-,hn⟩ := at_
    have hl' := hl
    rw [Exec.In,Exec.fp,ev] at hl
    have mem := staged hy
    have go (which : b = .take ∨ b = .free) (lane : ln t = 0) (hp : p + 2 = if b = .take then 3 else 2) (hj : j = if b = .take then 0 else 1) (hc : (t.1 : Nat) = c) : ∃ b t i, K.Moves b e t i ∧ (t.1 : Nat) = c := by
      obtain ⟨f,M⟩ := K.moves hx is which lane
      obtain rfl : f = e := Protocol.name_inj H (M.name.trans (by rw [hn,hp,hj]))
      exact ⟨b,t,i,M,hc⟩
    refine .inr ?_
    cases b with
    | take =>
      simp only [Beat.tail,Tree.allocTail] at mem hy
      split at mem <;> rename_i h0 <;> simp at mem
      · rw [ite_eq_left h0] at hy
        rcases p with _ | _ | _ | _ | _ | p <;> rcases j with _ | j <;> simp at hy <;> subst hy
        · simp [Ev.fp] at hl
        · simp only [Ev.fp] at hl; obtain ⟨_,_,_,_,e⟩ := mem_rectangle.1 hl; cases e; exact go (.inl rfl) h0 rfl rfl rfl
        · obtain ⟨_,-,e⟩ := List.mem_map.1 hl; cases e
        · simp [Ev.fp] at hl
        · simp [Ev.fp] at hl
      · subst mem; simp [Ev.fp] at hl
    | free =>
      simp only [Beat.tail] at mem hy
      split at mem <;> rename_i h0 <;> simp at mem
      rw [ite_eq_left h0] at hy
      rcases p with _ | p <;> rcases j with _ | _ | j <;> simp at hy <;> subst hy
      · simp [Ev.fp] at hl
      · simp only [Ev.fp] at hl; obtain ⟨_,_,_,_,e⟩ := mem_rectangle.1 hl; cases e; exact go (.inr rfl) h0 rfl rfl rfl
    | give =>
      simp only [Beat.tail] at mem
      split at mem <;> simp at mem
      subst mem; simp [Ev.fp] at hl
    | regs => simp [Beat.tail] at mem; subst mem; simp [Ev.fp] at hl
    | bar z => simp [Beat.tail,barEvs] at mem; rcases mem with rfl | rfl <;> simp [Ev.fp] at hl
    | _ => simp [Beat.tail] at mem
end Lachesis.GatedDelta
