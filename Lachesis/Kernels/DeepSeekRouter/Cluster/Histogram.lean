import Kernels.DeepSeekRouter.Cluster.Packed

/-! # Ticket assignment at one CTA

Invalid experts skip the increment. The weight store still takes place for
every slot in range. The second pass over this thread's input slots always
fails its entry test. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}

noncomputable def increment (r e : Nat) (v : Val) : Record :=
  ⟨[[.acc ⟨Region.hist.word r e,
    .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩]],[]⟩

def weightStore (t : S.Thread) (k : KLaunch) (x : Half) : Record :=
  writeVec [arrayBytes (S := S) k t .weight (2*slot t) 2] .weak 2 [x.raw]

structure Contribution where
  low : Half
  high : Half
  prior : Val
  pick : Nat

namespace Contribution
variable (d : Contribution)

def ticket : Nat := if d.high.bits < 256 then d.prior.loaded 4 d.pick else 0

def afterAtom : Nat := if d.high.bits < 256 then 77 else 73

def arrived (t : S.Thread) (k : KLaunch) : Nat :=
  if slot t < 8*rows k then d.afterAtom + 6 else 60

def counted (t : S.Thread) (k : KLaunch) : Regs :=
  [(66,extension d.high.raw),(73,d.ticket),(169,d.low.raw)] ++ slotRegs t k

def retained (t : S.Thread) (k : KLaunch) : Regs :=
  scanRegs t k ++ (if slot t < 8*rows k then [(66,extension d.high.raw),(73,d.ticket)] else [])

noncomputable def adds (t : S.Thread) (k : KLaunch) : Events :=
  reads t k d.low d.high ++
    if d.high.bits < 256 then [(76,increment (rank t) d.high.bits d.prior)] else []

noncomputable def actions (t : S.Thread) (k : KLaunch) : Events :=
  if slot t < 8*rows k then d.adds t k ++ [(d.afterAtom+2,weightStore t k d.low)] else []

def preferred (t : S.Thread) (k : KLaunch) (allow : Record → Prop) : Prop :=
  slot t < 8*rows k → d.high.bits < 256 →
    (∃ z, allow (increment (rank t) d.high.bits z)) → allow (increment (rank t) d.high.bits d.prior)

end Contribution

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem addSlot (H : History g S A B) (ht : t.1.val = 1)
    {x y : Half} (hy : y.bits < 256)
    (p : Segment T 56 76 212 2 0 (beforeAtom t A.ℓ x y) (reads t A.ℓ x y)) :
    ∃ d : Contribution, d.low = x ∧ d.high = y ∧ d.preferred t A.ℓ allow ∧
      Segment T 56 d.afterAtom 213 2 0 (d.counted t A.ℓ) (d.adds t A.ℓ) := by
  have h := text H ht
  have hr := (limits H ht).1
  let op : Instr Reg := .atom (.strong (.relaxed,.relaxed) .gpu) (.sp .shared) 4
    (.alu (.add 32)) 73 (.disp 180 32 0) [.imm 1]
  have l := p.here.fetch h rfl (show cluster.line 212 = (none,op) from rfl)
  let z := window t + 1152 + 4*y.bits
  have ha : (T.state 76).val (S.prog.env t) (.disp 180 32 0) = some z :=
    p.here.kn.opd h (show some (ofInt 32 (↑z + 0)) = some z
      from congrArg some (ofInt_add (by omega) (by unfold z window; omega)))
  have mem : (S.prog.env t).bytes (.sp .shared) 4 4 z =
      some (Region.hist.word (rank t) y.bits) :=
    own_word H ht .hist (by change 4*y.bits+4 ≤ 1024; omega)
  have step (u : Told) (f : Pick) : Instr.step (S.prog.env t) (T.state 76) u f op =
      some (increment (rank t) y.bits (u.own 0),((T.state 76).set 73 ((u.own 0).loaded 4 (f.num 0))).adv) := by
    simp only [op,Instr.step,ha,Option.bind_eq_bind,Option.bind_some,mem]; rfl
  obtain ⟨u,f,hs⟩ := T.took l ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨eq,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u f)))
  let d : Contribution := ⟨x,y,u.own 0,f.num 0⟩
  refine ⟨d,rfl,rfl,?_,?_⟩
  · rintro _ _ ⟨w,hw⟩
    have good : Follows (S := S) t.1 allow (T.recd 76) := by
      apply T.prefer
      refine ⟨_,_,valid_of l (step (.all w) .all),?_,?_,hw⟩
      · intro _ _ _ _ _ _ _ hr
        simp [increment,argumentRead] at hr
      · simp [increment,refused]
    rw [eq] at good
    exact good.2.2
  · have q : Segment T 56 77 213 2 0
        ((73,(u.own 0).loaded 4 (f.num 0))::beforeAtom t A.ℓ x y)
        (reads t A.ℓ x y ++ [(76,increment (rank t) y.bits (u.own 0))]) := by
      refine ⟨⟨p.path.act (p.toWalk.active h rfl) eq,?_⟩,?_⟩
      · change At _ (T.state (76+1)) _ _ _
        rw [hz]; exact (p.here.set _ _).next
      · change (T.state (76+1)).clu = _
        rw [hz]; exact p.phase
    simp only [Contribution.afterAtom,Contribution.adds,Contribution.counted,Contribution.ticket,d,hy,ite_true]
    exact q.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem countSlot (H : History g S A B) (ht : t.1.val = 1)
    {x y : Half} (p : Segment T 56 63 199 2 0 (loaded t A.ℓ x y) (reads t A.ℓ x y)) :
    ∃ d : Contribution, d.low = x ∧ d.high = y ∧ d.preferred t A.ℓ allow ∧
      Segment T 56 d.afterAtom 213 2 0 (d.counted t A.ℓ) (d.adds t A.ℓ) := by
  have p := testSlot H ht p
  by_cases hy : y.bits < 256
  · exact addSlot H ht hy (target H ht hy p)
  have p := p.branch (text H ht) rfl rfl (congrArg some (ind_one (show 256 ≤ y.bits by omega)))
  let d : Contribution := ⟨x,y,.num 0,0⟩
  refine ⟨d,rfl,rfl,fun _ he => (hy he).elim,?_⟩
  simp only [Contribution.afterAtom,Contribution.adds,Contribution.counted,Contribution.ticket,d,
    hy,ite_false,List.append_nil]
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem storeWeight (H : History g S A B) (ht : t.1.val = 1)
    (hs : slot t < 8*rows A.ℓ) (d : Contribution)
    (p : Segment T 56 d.afterAtom 213 2 0 (d.counted t A.ℓ) (d.adds t A.ℓ)) :
    Segment T 56 (d.arrived t A.ℓ) 778 2 0 (d.retained t A.ℓ) (d.actions t A.ℓ) := by
  have h := text H ht
  have hi := (slot_bound H ht).1
  have hn := H.contract.tokens
  have ha : 2 ∣ Arr.weight.addr A.ℓ := (H.contract.arrays .weight).2.1
  let z := Arr.weight.addr A.ℓ + 2*slot t
  obtain ⟨mem,lt⟩ := H.array_bytes .weight t (off := 2*slot t) (n := 2)
    (.inl rfl) (by decide) (by omega) (by change 2*slot t+2 ≤ 2*(8*rows A.ℓ); omega)
  have p := p.alu (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.next h rfl rfl rfl
  have p := p.put (ns := [d.low.raw]) (ls := [arrayBytes (S := S) A.ℓ t .weight (2*slot t) 2])
    h rfl rfl
    (show some (ofInt 64 (↑(z%2^64 : Nat) + 0)) = some z
      from congrArg some (ofInt_add (by unfold z; rw [Nat.mod_eq_of_lt lt]; omega) lt))
    rfl (by rw [List.length_singleton,Env.elems_one,mem]; rfl)
  have p := p.alu (ns := [slot t,2048]) (w := slot t + 2048)
    h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns := [slot t+2048,8*rows A.ℓ]) (w := 1) h rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_one (by omega)])
  have p := p.branch h rfl rfl rfl
  simp only [Contribution.arrived,Contribution.actions,Contribution.retained,hs,ite_true]
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem histogram (H : History g S A B) (ht : t.1.val = 1)
    (p : Segment T 56 56 192 2 0 (slotRegs t A.ℓ) []) :
    ∃ d : Contribution, d.preferred t A.ℓ allow ∧
      Segment T 56 (d.arrived t A.ℓ) 778 2 0 (d.retained t A.ℓ) (d.actions t A.ℓ) := by
  by_cases hs : slot t < 8*rows A.ℓ
  · obtain ⟨_,_,p⟩ := loadSlot H ht hs p
    obtain ⟨d,_,_,ok,p⟩ := countSlot H ht p
    exact ⟨d,ok,storeWeight H ht hs d p⟩
  let d : Contribution := ⟨⟨.num 0,0⟩,⟨.num 0,0⟩,.num 0,0⟩
  have h := text H ht
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.next h rfl rfl rfl
  have p := p.alu (ns := [slot t,8*rows A.ℓ]) (w := 1) h rfl rfl rfl rfl rfl
    ((slot_test H ht).trans (ind_one (by omega)))
  have p := p.branch h rfl rfl rfl
  refine ⟨d,fun e => (hs e).elim,?_⟩
  simp only [Contribution.arrived,Contribution.actions,Contribution.retained,hs,ite_false,List.append_nil]
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Router.Cluster
