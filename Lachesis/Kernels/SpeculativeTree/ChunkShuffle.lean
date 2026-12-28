import Kernels.SpeculativeTree.ChunkMeet

/-! # A shuffle-down followed by its guarded floating add -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {t : S.Thread} {x : Batch}
  {T : LaneTrack x t} {i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {a dst flag delta bound mask v k : Nat}

private theorem guard_add (p : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) chunkText.line 293 0)
    (hp : Nat.blt pc 293 = true)
    (hc : chunkText.line pc = (some (flag,true),.alu add dst [.reg dst,.reg a]))
    {u f : Nat} (hv : b.lookup a = some v) (hu : b.lookup dst = some u)
    (hf : b.lookup flag = some f) :
    ∃ w, (f ≠ 0 → add.gives [u,v] w) ∧ T.Walk i (j+1) (pc+1) m ((dst,w)::b) rs := by
  have l := p.here.fetch h hp hc
  by_cases h0 : f = 0
  · obtain ⟨can,after⟩ := Flow.skip l (by rw [p.here.guard hf,h0]; rfl)
    obtain ⟨hr,hz⟩ := after _ _ (T.valid ⟨_,_,can⟩)
    refine ⟨u,fun hn => (hn h0).elim,p.path.silent (p.live h hp) hr,?_⟩
    rw [hz]
    refine ⟨p.here.next.pc,p.here.mt,?_,trivial⟩
    intro a w hw
    rw [List.lookup_cons] at hw
    split at hw
    next he =>
      obtain rfl := beq_iff_eq.mp he
      cases hw
      exact p.here.kn hu
    exact p.here.kn hw
  · have on_ : Guard.eval (S.prog.env t) (T.state j) (some (flag,true)) = some true := by
      rw [p.here.guard hf]; simp [h0]
    have hvv : vals 0 b [.reg dst,.reg a] = some [u,v] := by simp [vals,opd,hu,hv]
    have can : Can (S.prog.env t) (T.state j) (.alu add dst [.reg dst,.reg a]) :=
      alu_can h p.here hvv rfl (AluOp.gives_f32_apply .add .rn false false _)
    have ht := Flow.took l on_ (T.valid (can.valid l on_))
    obtain ⟨eq,w,hw,hz⟩ := alu_did h p.here hvv rfl ht
    exact ⟨w,fun _ => hw,p.path.silent (p.live h hp) eq,hz⟩

def Down (tid k v : Nat) (u : Told) (w : Nat) : Prop :=
  ∀ l : Fin 32, l.val = tid%32+k → ∀ o, u.ins l = some o → add.gives [o.arg,v] w

private theorem lane (t : S.Thread) : (S.prog.env t).lane.val = t.2.2.val%32 := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

private theorem source_in {tid k : Nat} {l : Fin 32} (el : l.val = tid%32+k) :
    shflSrc .down (tid%32) k 31 = (l.val,true) := by
  have hl := l.isLt
  have h : k < 32 := by omega
  have hd : shflSrc .down (tid%32) k 31 =
      if tid%32+k < 32 then (tid%32+k,true) else (tid%32,false) :=
    (by decide : ∀ l < 32, ∀ n < 32, shflSrc .down l n 31 =
      if l+n < 32 then (l+n,true) else (l,false)) _ (Nat.mod_lt _ (by decide)) k h
  rw [hd,ite_eq_left (by omega : tid%32+k < 32),el]

theorem down (p : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) chunkText.line 293 0)
    (hp : Nat.blt pc 293 = true)
    (hc : chunkText.line pc =
      (none,.shfl .down dst flag (.reg a) (.reg delta) (.reg bound) (.reg mask)))
    (hp' : Nat.blt (pc+1) 293 = true)
    (hc' : chunkText.line (pc+1) = (some (flag,true),.alu add dst [.reg dst,.reg a]))
    (hv : b.lookup a = some v) (hk : b.lookup delta = some k)
    (hb : b.lookup bound = some 31) (hm : b.lookup mask = some full)
    (hne : a ≠ flag ∧ a ≠ dst ∧ dst ≠ flag) :
    ∃ u w f y, Down t.2.2.val k v u w ∧ T.Walk i (j+2) (pc+2) (m+1)
      ((dst,w)::(flag,f)::(dst,y)::b)
      (rs ++ [(j,Dispatch.ballot (S:=S) t m pc (v%2^32) u)]) := by
  let q := shflSrc .down (t.2.2.val%32) k 31
  let src : Fin 32 := ⟨q.1 % 32,Nat.mod_lt _ (by decide)⟩
  let f := if q.2 then 1 else 0
  let post (u : Told) := (u.ins src).map fun o => ((T.state j).set dst o.arg).set flag f
  let op : Instr Reg := .shfl .down dst flag (.reg a) (.reg delta) (.reg bound) (.reg mask)
  have step (u c) : Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op (v%2^32) false u c [] (post u) true := by
    have ha : (T.state j).val (S.prog.env t) (.reg a) = some v := p.here.kn hv
    have hd : (T.state j).val (S.prog.env t) (.reg delta) = some k := p.here.kn hk
    have ht : (T.state j).val (S.prog.env t) (.reg bound) = some 31 := p.here.kn hb
    simp only [op,Instr.step,ha,hd,ht,Option.bind_eq_bind,Option.bind_some,lane]
    rfl
  obtain ⟨u,z,hz,path,st⟩ := meet p h hp hc (v%2^32) post (fun _ => []) (fun _ => true)
    (p.here.kn hm) step rfl rfl rfl
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp hz
  have mid : T.Walk i (j+1) (pc+1) (m+1) ((flag,f)::(dst,o.arg)::b)
      (rs ++ [(j,Dispatch.ballot (S:=S) t m pc (v%2^32) u)]) := by
    refine ⟨path,?_⟩
    rw [st]
    exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,((p.here.set _ _).set _ _).kn,trivial⟩
  obtain ⟨w,hw,out⟩ := guard_add mid h hp' hc' (v:=v) (u:=o.arg) (f:=f)
    (by simp only [List.lookup_cons,show (a == flag) = false by simp [hne.1],
      show (a == dst) = false by simp [hne.2.1],hv])
    (by simp only [List.lookup_cons,beq_self_eq_true,show (dst == flag) = false by simp [hne.2.2]])
    (by simp only [List.lookup_cons,beq_self_eq_true])
  refine ⟨u,w,f,o.arg,?_,out⟩
  intro l hl o' he
  have eq : q = (l.val,true) := source_in hl
  have same : src = l := Fin.ext (by change q.1 % 32 = l.val; rw [eq]; exact Nat.mod_eq_of_lt l.isLt)
  rw [same] at ho
  obtain rfl := Option.some.inj (he.symm.trans ho)
  exact hw (by simp [f,eq])

end Lachesis.SpeculativeTree.Chunk
