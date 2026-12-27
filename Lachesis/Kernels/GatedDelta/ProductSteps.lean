import Kernels.GatedDelta.ProductPrepare
import Kernels.GatedDelta.ProductVote

/-! # A body as a list of steps, checked on the text

Between the task's symbolic arithmetic the product warps compute only
with stages, parities and fixed offsets. These depend on the chunk's
number modulo a small period. The list says what the warp does. One
evaluation of the text for each residue shows that it does that.
-/

namespace Lachesis.GatedDelta
open Front Flow

/-- The wait for turn `u` of chunk `n` of task `i`. -/
def Tree.await (c : Nat) (x : Channel) (back : Bool) (i n u : Nat) : Tree → Tree :=
  wait c (x.word back n) (x.turn i n u + if back then 0 else 1)

/-- What a step does, `j` being the chunk's distance from the first of the body. -/
inductive Act
  | await (x : Channel) (back : Bool) (j : Nat) (u : Nat := 0)
  | commit (x : Channel) (back : Bool) (j : Nat) (u : Nat := 0) (seat : Nat := 0)
  | fence (f : Fence)
  | product (depth j : Nat) (x : Nat → Slice)

/-- An act by every lane, or by the lane that the election at `vote` names. -/
structure Step where
  vote : Option Nat := none
  act : Act

namespace Act

def tree (c i n : Nat) : Act → Tree → Tree
  | .await x back j u => Tree.await c x back i (n+j) u
  | .commit x back j u seat => Tree.commit c (x.word back (n+j)) (x.turn i (n+j) u) seat
  | .fence f => Tree.fence f
  | .product depth j x => Tree.product c (x ((n+j) % depth))

def tick (i n : Nat) : Act → Option MbOp
  | .await x back j u => some (x.take back i (n+j) u)
  | .commit x back j u seat => some (x.give back i (n+j) u seat)
  | _ => none

/-- Whether the line does the act, `P` being a period of the numbers it uses, and what it writes. -/
def check (P i n : Nat) (b : Regs) : Act → Flow.Line → Option Regs
  | .await x back j u, (none,.waitLoop .acquire .cta r a .parity p [] r' false (some hint)) => do
    guard (2 * x.depth ∣ P ∧ r = r' ∧ opd 0 b a = some (adr (x.word back (n+j)).off) ∧ (opd 0 b hint).isSome ∧
      (opd 0 b p).map (Phase.odd .parity) = some ((x.turn i (n+j) u + if back then 0 else 1) % 2 == 0))
    pure [(r,1)]
  | .commit x back j _ seat, (none,.commit a none) => do
    guard (2 * x.depth ∣ P ∧ opd 0 b a = some (adr (x.word back (n+j)).off) ∧
      (x.word back (n+j)).mode.upd seat = .mb 1 0)
    pure []
  | .fence f, (none,.fence f') => do guard (f = f'); pure []
  | .product depth j x, (none,.mma .f16 rd 0 la ta rb ri ms none en) => do
    guard (depth ∣ P ∧ (x ((n+j) % depth)).Fits ∧ (x ((n+j) % depth)).Values b rd la ta rb ri ms en)
    pure []
  | _, _ => none

private theorem period {x : Channel} {P n n' i i' j u : Nat} (hP : 2 * x.depth ∣ P) (hn : n % P = n' % P)
    (hi : i % 2 = i' % 2) (back : Bool) :
    x.word back (n+j) = x.word back (n'+j) ∧ x.turn i (n+j) u % 2 = x.turn i' (n'+j) u % 2 := by
  have e : n % (2*x.depth) = n' % (2*x.depth) := by
    rw [← Nat.mod_mod_of_dvd n hP,hn,Nat.mod_mod_of_dvd n' hP]
  cases x <;> simp only [Channel.word,Channel.turn,Channel.depth,MbWord.mk.injEq,true_and] at e ⊢ <;> omega

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {P i i' n n' pc s m : Nat}
  {b base ys : Regs} {q : Tree} {a : Act}

theorem walk (h : Setup k d) (hp : Nat.blt pc Site.length = true) (hn : n % P = n' % P) (hi : i % 2 = i' % 2)
    (hs : a.check P i' n' b (line pc) = some ys)
    (cont : Walk (env k d t) s (pc+1) m (ys ++ b ++ base) q) :
    Walk (env k d t) (s+1) pc m (b ++ base) (a.tree t.1 i n q) := by
  unfold Act.check at hs
  split at hs <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,
    Option.some.injEq,reduceCtorEq] at hs
  · rename_i x back j u r e p r' hint hc
    obtain ⟨_,cond,hs⟩ := hs
    obtain ⟨hP,rfl,ha,hh,hv⟩ := cond
    subst hs
    obtain ⟨v,hp',hv⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hh
    obtain ⟨e1,e2⟩ := period (j := j) (u := u) hP hn hi back
    refine Walk.wait h hp hc (e1 ▸ Assembly.opd_more ha) (Assembly.opd_more hp')
      (by rw [Assembly.opd_more hy]; rfl) (Nat.mod_lt _ x.depth_pos) ?_ cont
    rw [hv,Nat.add_mod,← e2,← Nat.add_mod]
  · rename_i x back j u seat e hc
    obtain ⟨_,cond,hs⟩ := hs
    cases hs
    obtain ⟨hP,ha,hu⟩ := cond
    obtain ⟨e1,_⟩ := period (j := j) (u := u) hP hn hi back
    rw [← e1] at ha hu
    exact Walk.commit h hp hc (Assembly.opd_more ha) (Nat.mod_lt _ x.depth_pos) hu cont
  · rename_i f f' hc
    obtain ⟨_,cond,hs⟩ := hs
    subst cond
    cases hs
    exact Walk.fence h hp hc cont
  · rename_i depth j x rd la ta rb ri ms en hc
    obtain ⟨_,cond,hs⟩ := hs
    cases hs
    obtain ⟨hP,fit,a1,a2,a3,a4,a5,a6,a7⟩ := cond
    have e : (n+j) % depth = (n'+j) % depth := by
        rw [Nat.add_mod,← Nat.mod_mod_of_dvd n hP,hn,Nat.mod_mod_of_dvd n' hP,← Nat.add_mod]
    change Walk _ _ _ _ _ (Tree.product _ (x ((n+j) % depth)) q)
    rw [e]
    exact Walk.mma h hp hc fit ⟨a1,Assembly.opd_more a2,Assembly.opd_more a3,
      Assembly.opd_more a4,Assembly.opd_more a5,Assembly.vals_more a6,Assembly.opd_more a7⟩ cont

end Act

namespace Step

def tree {k : KLaunch} (t : Thread k) (i n : Nat) (s : Step) (q : Tree) : Tree :=
  match s.vote with
  | none => s.act.tree t.1 i n q
  | some pc => Tree.whenElected t pc (s.act.tree t.1 i n q) q

/-- What the lane contributes to the mbarriers. -/
def ticks (elect : Bool) (i n : Nat) (s : Step) : List MbOp :=
  if s.vote.isNone || elect then (s.act.tick i n).toList else []

/-- The silent lines from `pc` on, with what they write. -/
noncomputable def rest : Nat → Nat → Regs → Nat × Regs
  | 0, pc, _ => (pc,[])
  | len+1, pc, b => match Nat.blt pc Site.length, Assembly.write b (line pc) with
    | true, some w => let z := rest len (pc+1) (w ++ b); (z.1,z.2 ++ w)
    | _, _ => (pc,[])

/-- The registers' numbers after the step and the line where it ends. -/
noncomputable def check (P i n lim pc : Nat) (b : Regs) (s : Step) : Option (Nat × Regs) :=
  let (pc,ys) := rest 99 pc b
  let b := ys ++ b
  match s.vote with
  | none => do
    guard (Nat.blt pc Site.length = true)
    let w ← s.act.check P i n b (line pc)
    pure (pc+1,w ++ ys)
  | some v => do
    let (r,j) ← ballot v
    let (stop,zs) := rest 99 (v+3) b
    guard (pc = v ∧ j = stop+1 ∧ Nat.blt stop Site.length = true ∧ lim ≤ r ∧
      b.all (fun z => z.1 < r) = true ∧ zs.all (fun z => r ≤ z.1) = true)
    guard (s.act.check P i n (zs ++ b) (line stop) = some [])
    pure (j,ys)

noncomputable def all (P i n lim : Nat) : Nat → Regs → List Step → Option (Nat × Regs)
  | pc, _, [] => some (pc,[])
  | pc, b, s::ss => do
    let (pc,ys) ← check P i n lim pc b s
    let (stop,zs) ← all P i n lim pc (ys ++ b) ss
    pure (stop,zs ++ ys)

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {P i i' n n' lim pc stop len fuel m : Nat}
  {b base out : Regs} {q : Tree} {s : Step} {ss : List Step} {z : Nat × Regs}

private theorem rest_walk (h : Setup k d) (hz : rest len pc b = z) :
    pc ≤ z.1 ∧ ∀ {fuel m : Nat} {q : Tree}, Walk (env k d t) fuel z.1 m (z.2 ++ b ++ base) q →
      Walk (env k d t) (fuel+(z.1-pc)) pc m (b ++ base) q := by
  induction len generalizing pc b z with
  | zero => subst hz; exact ⟨le_rfl,fun w => Go.mono w (by omega)⟩
  | succ len ih =>
    unfold rest at hz
    split at hz
    · rename_i w hp hw
      obtain ⟨le,go⟩ := ih (pc := pc+1) (b := w ++ b) rfl
      subst hz
      refine ⟨by dsimp only; omega,fun c => ?_⟩
      have := go (by simpa only [List.append_assoc] using c)
      rw [List.append_assoc] at this
      refine Go.mono (Assembly.walk h (out := w) (len := 1) (Nat.blt_eq.mp hp) ?_ (by simpa only [List.append_assoc] using this)) (by dsimp only; omega)
      simp [Assembly.prepare,hw]
    · subst hz; exact ⟨le_rfl,fun w => Go.mono w (by omega)⟩

theorem walk (h : Setup k d) (hn : n % P = n' % P) (hi : i % 2 = i' % 2)
    (low : base.all (fun z => z.1 < lim) = true) (hs : s.check P i' n' lim pc b = some z)
    (cont : ∀ m, Walk (env k d t) fuel z.1 m (z.2 ++ b ++ base) q) :
    pc ≤ z.1 ∧ ∀ m, Walk (env k d t) (fuel+(z.1-pc)) pc m (b ++ base) (s.tree t i n q) := by
  obtain ⟨vote,act⟩ := s
  unfold Step.check at hs
  dsimp only at hs
  generalize hr : rest 99 pc b = r0 at hs
  obtain ⟨p,ys⟩ := r0
  obtain ⟨le,go⟩ := rest_walk (t := t) (base := base) h hr
  dsimp only at hs le go
  cases vote with
  | none =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,Option.some.injEq] at hs
    obtain ⟨_,hp,w,hw,rfl⟩ := hs
    refine ⟨by dsimp only; omega,fun m => ?_⟩
    refine Go.mono (go (Act.walk h hp hn hi hw ?_)) (n := fuel+1+(p-pc)) (by dsimp only; omega)
    simpa only [List.append_assoc] using cont m
  | some v =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,Option.some.injEq] at hs
    obtain ⟨⟨r,j⟩,hb,_,⟨rfl,hj,hp,hl,hy,hw⟩,_,hact,rfl⟩ := hs
    dsimp only at hj hact cont ⊢
    generalize hr' : rest 99 (p+3) (ys ++ b) = r1 at *
    obtain ⟨stop,zs⟩ := r1
    obtain ⟨le',go'⟩ := rest_walk (t := t) (base := base) h hr'
    dsimp only at *
    subst hj
    have below : (ys ++ b ++ base).all (fun z => z.1 < r) = true := by
      rw [List.all_append,hy,Bool.true_and]
      exact List.all_eq_true.mpr fun z hz => decide_eq_true
        (Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp low z hz)) hl)
    refine ⟨by omega,fun m => ?_⟩
    refine Go.mono (go (fuel := fuel+1+(stop-(p+3))+3) (Walk.vote h hb below (n := fuel+1+(stop-(p+3))) (fun _ => ?_) (fun _ => Go.mono (cont _) (by omega)))) (by omega)
    refine Go.mono (go' (Act.walk h hp hn hi hact ?_)) le_rfl
    exact Walk.select zs.length r (keep := []) (cont _) below (by simpa using hw) (by simp) trivial

private theorem all_walk (h : Setup k d) (hn : n % P = n' % P) (hi : i % 2 = i' % 2)
    (low : base.all (fun z => z.1 < lim) = true) (hs : all P i' n' lim pc b ss = some z)
    (cont : ∀ m, Walk (env k d t) fuel z.1 m (z.2 ++ b ++ base) q) :
    pc ≤ z.1 ∧ ∀ m, Walk (env k d t) (fuel+(z.1-pc)) pc m (b ++ base) (ss.foldr (Step.tree t i n) q) := by
  induction ss generalizing pc b z with
  | nil => cases hs; exact ⟨le_rfl,fun m => Go.mono (cont m) (by omega)⟩
  | cons s ss ih =>
    simp only [all,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hs
    obtain ⟨⟨p,ys⟩,h1,⟨stop,zs⟩,h2,rfl⟩ := hs
    obtain ⟨l2,w2⟩ := ih h2 (by simpa only [List.append_assoc] using cont)
    obtain ⟨l1,w1⟩ := walk (t := t) h hn hi low h1 w2
    dsimp only at *
    exact ⟨by omega,fun m => Go.mono (w1 m) (by omega)⟩

/-- The body reads only `vars`, numbers fixed by the residues, and leaves `keep`. Whatever else it
writes is at or above `lim`, where the surrounding code has nothing. -/
noncomputable def ok (P i n lim pc stop : Nat) (vars keep : Regs) (ss : List Step) : Bool :=
  match all P i n lim pc vars ss with
  | none => false
  | some (last,out) => decide (last = stop) && keep.all (fun z => (out ++ vars).lookup z.1 == some z.2) &&
      out.all fun z => decide (lim ≤ z.1) || (keep.lookup z.1).isSome

theorem run (h : Setup k d) {vars keep : Regs} (hs : ok P i' n' lim pc stop vars keep ss = true)
    (hn : n % P = n' % P) (hi : i % 2 = i' % 2) (low : base.all (fun z => z.1 < lim) = true)
    (src : Keeps base vars)
    (cont : ∀ m, Walk (env k d t) fuel stop m (keep ++ base) q) (m : Nat) :
    Walk (env k d t) (fuel+(stop-pc)) pc m base (ss.foldr (Step.tree t i n) q) := by
  unfold ok at hs
  split at hs
  · cases hs
  rename_i last out hall
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨rfl,hk⟩,hout⟩ := hs
  have sub {x v : Nat} (hx : base.lookup x = some v) : x < lim := by
    obtain ⟨l,r,rfl,-⟩ := List.lookup_eq_some_iff.mp hx
    exact of_decide_eq_true (List.all_eq_true.mp low (x,v) (by simp))
  have look (x v : Nat) (hx : (keep ++ base).lookup x = some v) : (out ++ vars ++ base).lookup x = some v := by
    rw [List.lookup_append] at hx
    cases hl : keep.lookup x with
    | some w =>
      rw [hl,Option.some_or] at hx
      cases hx
      obtain ⟨l,r,rfl,-⟩ := List.lookup_eq_some_iff.mp hl
      exact Assembly.lookup (beq_iff_eq.mp (List.all_eq_true.mp hk (x,v) (by simp)))
    | none =>
      rw [hl,Option.none_or] at hx
      rw [List.append_assoc,List.lookup_append]
      cases ho : out.lookup x with
      | none =>
        rw [Option.none_or,List.lookup_append]
        cases hv : vars.lookup x with
        | none => exact hx
        | some w => rw [Option.some_or,← src.lookup hv,hx]
      | some w =>
        obtain ⟨l,r,he,-⟩ := List.lookup_eq_some_iff.mp ho
        have := List.all_eq_true.mp hout (x,w) (by rw [he]; simp)
        simp only [hl,Bool.or_eq_true,decide_eq_true_eq,Option.isSome_none,Bool.false_eq_true,or_false] at this
        exact absurd (sub hx) (by omega)
  have go := (all_walk (t := t) (fuel := fuel) (q := q) h hn hi low hall
    (fun m s hs => cont m s ⟨hs.pc,hs.mt,fun x v hx => hs.kn (look x v hx),trivial⟩)).2 m
  intro s hs
  refine go s ⟨hs.pc,hs.mt,?_,trivial⟩
  intro x v hx
  apply hs.kn
  rw [List.lookup_append] at hx
  cases hv : vars.lookup x with
  | some w => rw [hv,Option.some_or] at hx; cases hx; exact src.lookup hv
  | none => simpa only [hv,Option.none_or] using hx

end Step
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Step.run
