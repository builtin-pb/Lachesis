import Kernels.GatedDelta.OutputGate
import Kernels.GatedDelta.LoaderRing
import Kernels.GatedDelta.ProductTask

/-! # The chunk's sums and βs go into their stages

After the sums each lane waits for the gates' stage to be free, stores
its four numbers and arrives, and then does the same for the βs with two
asynchronous copies. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m pc : Nat} {b : Regs} {q : Tree}

namespace Output

theorem word_bytes (h : Setup k d) (t : Thread k) {o : Nat} (ho : o + 4 ≤ smBytes ∧ o % 4 = 0) :
    (env k d t).bytes (.sp .shared) 4 4 (adr o) = some (word t.1 o) :=
  h.bytesOwn t (.inl rfl) ho.1 (by decide) ho.2 (by decide)

theorem word_elems (h : Setup k d) (t : Thread k) {o : Nat} (ho : o + 4 ≤ smBytes ∧ o % 4 = 0) :
    (env k d t).elems (.sp .shared) 4 1 (adr o) = some [word t.1 o] := by
  rw [Env.elems_one,word_bytes h t ho]; rfl

theorem fed (h : Setup k d) {o r last hd v : Nat} {dst src size : Src Nat} (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.cpAsync dst src 4 size)) (ha : opd 0 b dst = some (adr o)) (hs : opd 0 b src = some v)
    (hv : r < last → v = Arr.beta.addr k + 4*(32*r+hd)) (hn : opd 0 b size = some (if r < last then 4 else 0))
    (ho : o + 4 ≤ smBytes ∧ o % 4 = 0) (lt : hd < 32) (hT : last ≤ T k)
    (cont : Walk (env k d t) n (pc+1) m b q) : Walk (env k d t) (n+1) pc m b (feed t o r last hd q) := by
  have ht := h.ofText t
  refine Walk.record h (after := fun _ _ s => s.adv) hp hc ?_ (fun _ _ _ hs => ⟨_,hs.next,cont⟩)
  intro s hz u w
  have he := word_bytes h t ho
  by_cases hr : r < last
  · have hg := numbers h t (x := .beta) (.inr rfl) lt (hr.trans_le hT)
    rw [Env.elems_one,← hv hr] at hg
    obtain ⟨ls,hg,e⟩ := Option.map_eq_some_iff.mp hg
    cases e
    rw [hv hr] at hg
    simp only [Instr.step,hz.kn.opd ht ha,hz.kn.opd ht hs,hz.kn.opd ht hn,hr,↓reduceIte,Option.bind_eq_bind,Option.bind_some,he]
    simp [guard,hg,hv hr,show List.take 4 (word t.1 o) = word t.1 o from rfl]
  · simp only [Instr.step,hz.kn.opd ht ha,hz.kn.opd ht hs,hz.kn.opd ht hn,hr,↓reduceIte,Option.bind_eq_bind,Option.bind_some,he]
    simp [guard]

theorem told (h : Setup k d) {w : MbWord} {phase seat : Nat} {a : Src Nat} (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.cpArrive false a)) (ha : opd 0 b a = some (adr w.off)) (hw : w.stage < w.channel.depth)
    (hu : w.mode.upd seat = .mb 1 0) (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (arrived t.1 w phase seat q) := by
  refine Walk.record h (after := fun _ _ s => s.adv) hp hc ?_ (fun _ _ _ hs => ⟨_,hs.next,cont⟩)
  intro s hs u v
  simp [Instr.step,hs.kn.opd (h.ofText t) ha,h.word t (.inl rfl) (MbWord.room hw),hu]

theorem waited (h : Setup k d) {a : AsyncWait} (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.asyncWait a))
    (cont : Walk (env k d t) n (pc+1) m b q) : Walk (env k d t) (n+1) pc m b (Tree.asyncWait a q) :=
  Walk.record h (after := fun _ _ s => s.adv) hp hc (fun _ _ _ _ => rfl) (fun _ _ _ hs => ⟨_,hs.next,cont⟩)

/-- A lane's word in the stage of chunk `z`. -/
theorem placed (h : Setup k d) (t : Thread k) (z base u : Nat) (hu : u < 2) (hb : base < 2^18) :
    ofInt 32 ((AluOp.apply (.add 32) [AluOp.apply (.add 32) [1024,AluOp.apply (.and 32) [AluOp.apply (.shl 32) [t.2.val,2],124]],
      AluOp.apply (.shl 32) [z%5,8]] : Int) + (base+128*u : Nat)) = adr (place base z u (ln t)) := by
  have lane : ∀ x < 384, AluOp.apply (.and 32) [AluOp.apply (.shl 32) [x,2],124] = 4*(x%32) := by decide +kernel
  have : t.2.val/32 < 12 := h.wp_lt t
  rw [show ln t = t.2.val%32 from rfl,lane _ (by omega),a_shl (P := 256) rfl,a_add,a_add,← Nat.cast_add,ofInt_nat (by omega)]
  unfold place adr; omega

theorem placed_sum (h : Setup k d) (t : Thread k) (z base u : Nat) (hu : u < 2) (hb : base < 2^18) :
    ofInt 32 ((AluOp.apply (.add 32) [AluOp.apply (.add 32) [AluOp.apply (.add 32) [1024,AluOp.apply (.and 32) [AluOp.apply (.shl 32) [t.2.val,2],124]],
      AluOp.apply (.shl 32) [z%5,8]],base+128*u] : Int) + 0) = adr (place base z u (ln t)) := by
  rw [← placed h t z base u hu hb,Int.add_zero,a_add (y := base+128*u),← Nat.cast_add]
  unfold ofInt; push_cast; omega

theorem placed_ok {z base u l : Nat} (hz : u < 2) (hl : l < 32) (hb : base % 4 = 0) (top : base ≤ 224768) :
    place base z u l + 4 ≤ smBytes ∧ place base z u l % 4 = 0 := by unfold place smBytes; omega

/-- The stage and the parity that a copy reads for each ring, and the first register of its wait. -/
def gateRing : Fin 5 → Nat × Nat × Nat := fun c =>
  [(7336,7335,7557),(7637,7639,7748),(7336,7335,7939),(8019,8021,8130),(7336,7335,8325)][c.val]
def betaRing : Fin 5 → Nat × Nat × Nat := fun c =>
  [(7337,7338,7569),(7641,7643,7762),(7337,7338,7951),(8023,8025,8144),(7337,7338,8340)][c.val]
/-- The address of the lane's first β, whether each of its rows is before the end, and the lane. -/
def betas : Fin 5 → Nat × Nat × Nat × Nat := fun c =>
  [(7465,7469,7468,7460),(7655,7660,7659,7646),(7846,7851,7850,7837),(8037,8042,8041,8028),(8233,8237,8235,8224)][c.val]

/-- The two rings before copy `c`, for chunk `z`. The second and the fourth take over a stage not yet wrapped. -/
def rings (c : Fin 5) (z : Nat) : Regs :=
  if c = 1 then [(7561,AluOp.apply (.add 32) [(z-1)%5,1]),(7335,Loader.par .gate (z-1)),(7573,AluOp.apply (.add 32) [(z-1)%5,1]),(7338,Loader.par .beta (z-1))]
  else if c = 3 then [(7943,AluOp.apply (.add 32) [(z-1)%5,1]),(7335,Loader.par .gate (z-1)),(7955,AluOp.apply (.add 32) [(z-1)%5,1]),(7338,Loader.par .beta (z-1))]
  else [(7336,z%5),(7335,Loader.par .gate z),(7337,z%5),(7338,Loader.par .beta z)]

/-- What the warp keeps for task `i`, the output's ring at chunk `y`. -/
def during (t : Thread k) (i y : Nat) : Regs :=
  let s := seqNo k t.1 i
  let hd := headNo k t.1 i
  [(7361,start k s),(7363,rowEnd k t.1 i),(7402,(rows k s+63)/64-1),(7405,hd/2),(7407,hd%2),(7375,(rows k s+127)/128),
   (7345,work k t.1 3),(7308,task k t.1 i),(7355,B k*32),(7354,y%2),(7356,y/2%2),
   (7310,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]),(7311,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),
   (7312,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]),(7313,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1])] ++ held t

/-- What the loop over the chunks counts, before chunk `j`. -/
def counts (t : Thread k) (a N j y : Nat) : Regs :=
  [(8162,a+64*j+ln t),(8163,32*(a+64*j)),(8164,2*N),(8165,(2^32-2*N+j)%2^32),(8166,a+64*j+256),(8167,j),(8168,y%2)]

/-- What copy `c` leaves for the lines after it besides the rings, having prepared chunk `j`. -/
def leaves (t : Thread k) (c : Fin 5) (a N j y : Nat) : Regs :=
  match c with
  | 0 => [(7466,a+ln t)] | 2 => [(7847,a+ln t)] | 4 => counts t a N (j-4) y | _ => []

def ready (t : Thread k) (c : Fin 5) (z β r last : Nat) : Regs :=
  [((gateRing c).1,z%5),((gateRing c).2.1,Loader.par .gate z),((betaRing c).1,z%5),((betaRing c).2.1,Loader.par .beta z),
   ((betas c).1,β),((betas c).2.1,ind (r < last)),((betas c).2.2.1,ind (r+32 < last)),((betas c).2.2.2,t.2)]

/-- An arrival at a word that tracks no bytes. -/
theorem plain {x : Channel} (hx : x ∈ [.gate,.beta,.output]) (z : Nat) {seat : Nat} (hs : seat < 32) {back : Bool} : (x.word back z).mode.upd seat = .mb 1 0 := by
  fin_cases hx <;> cases back <;> simp [Channel.word,MbWord.mode,Channel.parts,Channel.fullCount,Channel.backCount,Exec.Ring.Mode.upd] <;> omega

/-- The line after each copy, and the copy that follows. -/
def after : Fin 5 → Nat := fun c => [6712,6902,7081,7271,7464][c.val]
def follow : Fin 5 → Fin 5 := fun c => [1,2,3,4,4][c.val]

theorem size {p : Prop} [Decidable p] : AluOp.apply .selp [0,4,AluOp.apply (.xor 1) [ind p,1]] = if p then 4 else 0 := by
  unfold ind; split <;> rfl

theorem wrapped (x : Channel) {D : Nat} (hx : x.depth = D) (z : Nat) :
    let a := AluOp.apply (.add 32) [z%D,1]
    let p := AluOp.apply (.setp .eq 32 false) [a,D]
    AluOp.apply .selp [0,a,p] = (z+1)%D ∧ AluOp.apply (.xor 32) [Loader.par x z,AluOp.apply .selp [1,0,p]] = Loader.par x (z+1) := by
  have := Loader.wrap x z
  have small := Loader.depth x
  have := Nat.mod_lt z x.depth_pos
  subst hx
  dsimp only at this ⊢
  rw [a_add,Nat.mod_eq_of_lt (a := z%x.depth+1) (by omega),a_eq,Nat.mod_eq_of_lt (a := z%x.depth+1) (by omega),Nat.mod_eq_of_lt (a := x.depth) (by omega)]
  assumption

theorem issued (h : Setup k d) (c : Fin 5) {i j z y a N β r last : Nat} {x x' g g' : Nat} (hT : last ≤ T k)
    (h0 : r < last → ofInt 64 ((β : Int)+0) = Arr.beta.addr k + 4*(32*r+headNo k t.1 i))
    (h1 : r+32 < last → ofInt 64 ((AluOp.apply (.add 64) [β,4096] : Int)+0) = Arr.beta.addr k + 4*(32*(r+32)+headNo k t.1 i))
    (cont : ∀ m, Walk (env k d t) n (after c) m (rings (follow c) (z+1) ++ leaves t c a N j y ++ during t i y) q) (m : Nat) :
    Walk (env k d t) (n+60) (site c + 54) m
      ((seen c+74,g')::(seen c+73,g)::(seen c+72,x')::(seen c+68,x)::(ready t c z β r last ++ leaves t c a N j y ++ during t i y))
      (Tree.await t.1 .gate true i z 0 <|
        Tree.store 4 [word t.1 (place 222208 z 0 (ln t))] [x] <| Tree.store 4 [word t.1 (place 222208 z 1 (ln t))] [x'] <|
        Tree.store 4 [word t.1 (place 223488 z 0 (ln t))] [g] <| Tree.store 4 [word t.1 (place 223488 z 1 (ln t))] [g'] <|
        Tree.arrive t.1 (Channel.gate.word false z) (Channel.gate.turn i z 0) (ln t) <|
        Tree.await t.1 .beta true i z 0 <|
        feed t (place 224768 z 0 (ln t)) r last (headNo k t.1 i) <| feed t (place 224768 z 1 (ln t)) (r+32) last (headNo k t.1 i) <|
        arrived t.1 (Channel.beta.word false z) (Channel.beta.turn i z 0) (ln t) q) := by
  have ht := h.ofText t
  have hh := head_lt k t.1 i
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have gates : Loader.Await .gate (site c+54) (gateRing c).2.2 (gateRing c).1 (gateRing c).2.1 := by
    fin_cases c <;> exact ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩
  have betas : Loader.Await .beta ([6695,6881,7064,7250,7441][c.val]) (betaRing c).2.2 (betaRing c).1 (betaRing c).2.1 := by
    fin_cases c <;> exact ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩
  fin_cases c
  all_goals
    refine Go.mono (n := n+50) (Loader.await h .gate z gates rfl rfl rfl rfl ?_) (by omega)
    repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Walk.store h rfl rfl (congrArg some (placed h t z 222208 0 (by decide) (by decide))) rfl (word_elems h t (placed_ok (by decide) hl (by decide) (by decide))) ?_
    refine Walk.store h rfl rfl (congrArg some (placed h t z 222208 1 (by decide) (by decide))) rfl (word_elems h t (placed_ok (by decide) hl (by decide) (by decide))) ?_
    refine Walk.store h rfl rfl (congrArg some (placed h t z 223488 0 (by decide) (by decide))) rfl (word_elems h t (placed_ok (by decide) hl (by decide) (by decide))) ?_
    refine Walk.store h rfl rfl (congrArg some (placed h t z 223488 1 (by decide) (by decide))) rfl (word_elems h t (placed_ok (by decide) hl (by decide) (by decide))) ?_
    repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Walk.arrive h (w := Channel.gate.word false z) (tx := 0) rfl rfl (.inl rfl) (congrArg some (Loader.arriveDisp .gate z)) rfl rfl (Nat.mod_lt _ (by decide)) (plain (by decide) _ hl) fun _ => ?_
    refine Loader.await h .beta z betas rfl rfl rfl rfl ?_
    repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine fed h rfl rfl (congrArg some (placed_sum h t z 224768 0 (by decide) (by decide))) rfl h0 (congrArg some size) (placed_ok (by decide) hl (by decide) (by decide)) hh hT ?_
    repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine fed h rfl rfl (congrArg some (placed_sum h t z 224768 1 (by decide) (by decide))) rfl h1 (congrArg some size) (placed_ok (by decide) hl (by decide) (by decide)) hh hT ?_
    refine told h (w := Channel.beta.word false z) rfl rfl (congrArg some (Loader.arriveDisp .beta z)) (Nat.mod_lt _ (by decide)) (plain (by decide) _ hl) ?_
    first
    | refine Go.mono (n := n) (Go.sel ?_ (cont _)) (by omega)
    | refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl rfl (Go.mono (n := n) (Go.sel ?_ (cont _)) (by omega)))
    first
    | (repeat' first | exact True.intro | refine And.intro rfl ?_); done
    | refine ⟨congrArg some (wrapped .gate rfl z).1,congrArg some (wrapped .gate rfl z).2,congrArg some (wrapped .beta rfl z).1,congrArg some (wrapped .beta rfl z).2,?_⟩
      repeat' first | exact True.intro | refine And.intro rfl ?_

end Output
end Lachesis.GatedDelta
