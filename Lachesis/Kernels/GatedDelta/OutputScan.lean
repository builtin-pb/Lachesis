import Kernels.GatedDelta.OutputTree
import Kernels.GatedDelta.LoaderPoint
import Kernels.GatedDelta.LoaderSeed
import Kernels.GatedDelta.Bounds
import Proofs.Kit.ApproxTotal

/-! # The logarithms of a chunk's gates, summed over the lanes

The five copies of the text are alike from `site c - 6` on, up to a
shift of the registers. Both halves of a lane go in one 64-bit register. -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (f32)
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m pc x : Nat} {b : Regs}

theorem Walk.calc (h : Setup k d) {op : AluOp} {as : List (Src Nat)} {ns : List Nat} {next : Nat → Tree}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.alu op x as)) (hs : vals 0 b as = some ns)
    (hl : as.length = op.arity) (he : ∃ v, op.gives ns v)
    (cont : ∀ v, Walk (env k d t) n (pc+1) m ((x,v)::b) (next v)) :
    Walk (env k d t) (n+1) pc m b (Tree.calc op ns next) := by
  have ht := h.ofText t
  refine issue ht hp hc (fun s hz => alu_can ht hz hs hl he.choose_spec) fun s r z u v hz step => ?_
  simp only [Instr.step,hz.kn.opds ht hs,hl,Option.bind_eq_bind,Option.bind_some,true_and,Option.bind_eq_some_iff,
    Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,hg,rfl,rfl⟩ := step
  exact ⟨⟨rfl,hg⟩,fun _ _ => ⟨hz.mt,cont _ _ (hz.set x _).next⟩⟩

theorem Walk.approx (h : Setup k d) {g : Float.Fn} {as : List (Src Nat)} {ns : List Nat} {next : Nat → Tree}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.approx g true x as)) (hs : vals 0 b as = some ns)
    (hl : as.length = g.arity)
    (cont : ∀ v, Walk (env k d t) n (pc+1) m ((x,v)::b) (next v)) :
    Walk (env k d t) (n+1) pc m b (Tree.approx g ns next) := by
  have ht := h.ofText t
  refine Go.step ht hp hc (fun s hz => ?_) fun s r z hz ⟨u,v,step⟩ _ => ?_
  · obtain ⟨w,hw⟩ := Float.holds_total g true ns
    classical
    exact ⟨.all,⟨fun _ => 0,fun g' f xs => if h : Float.Holds g' f xs w then some ⟨w,h⟩ else none⟩,⟨[],[]⟩,(s.set x w).adv,
      by simp [Instr.step,hz.kn.opds ht hs,hl,guard,hw]⟩
  · simp only [Instr.step,hz.kn.opds ht hs,hl,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,-,⟨w,hw⟩,-,rfl,rfl⟩ := step
    let p : Pick := ⟨fun _ => w,fun _ _ _ => none⟩
    have hz := (hz.set x w).next
    exact .inl ⟨some ⟨m,_,u,p,_⟩,next w,_,_,_,⟨_,_,rfl,⟨rfl,rfl,rfl,rfl,hw⟩,⟨rfl,trivial⟩,hz.mt,rfl⟩,hz.mt ▸ hz,hz.mt ▸ cont w⟩

/-- Registers may be presented a second time, and dropped again. -/
theorem Walk.shadow {e : Env Nat Loc} {out focus : Regs} {q : Tree} (saved : Keeps b focus) :
    Walk e n pc m (out ++ (focus ++ b)) q ↔ Walk e n pc m (out ++ b) q := by
  have look (x : Nat) : (out ++ (focus ++ b)).lookup x = (out ++ b).lookup x := by
    simp only [List.lookup_append]
    cases hf : focus.lookup x with
    | none => rfl
    | some y => rw [saved.lookup hf]; rfl
  have knows {z : State} : Knows z (out ++ (focus ++ b)) ↔ Knows z (out ++ b) := by unfold Knows; simp only [look]
  exact ⟨fun go s hs => go s ⟨hs.pc,hs.mt,knows.mpr hs.kn,hs.rest⟩,fun go s hs => go s ⟨hs.pc,hs.mt,knows.mp hs.kn,hs.rest⟩⟩

theorem add_total (a b : Nat) : ∃ v, Output.add.gives [a,b] v :=
  Output.add.exists_result (by decide +kernel) _

theorem unpacked (x y : Nat) : bits (AluOp.apply (.pack 32) [x,y]) 0 32 = x%2^32 ∧ bits (AluOp.apply (.pack 32) [x,y]) 32 32 = y%2^32 := by
  change bits (x%2^32 + 2^32*(y%2^32)) 0 32 = _ ∧ bits (x%2^32 + 2^32*(y%2^32)) 32 32 = _
  unfold bits; omega

namespace Output

/-- The register that receives the first shuffle of each copy. -/
def seen : Fin 5 → Nat := fun c => [7482,7673,7864,8055,8250][c.val]

/-- Which lanes have a lane `2^p` below, as the text tests it. -/
def tests (r l : Nat) : Regs :=
  [(r-8,ind (l = 0)),(r-9,ind (1 < l)),(r-10,ind (3 < l)),(r-11,ind (7 < l)),(r-12,ind (15 < l))]

/-- One lane's halves before shuffle pair `p`, in three registers. -/
def halves (r p x y w : Nat) : Regs :=
  if p = 0 then [(r-1,w),(r-2,y),(r-4,x)] else [(r+14*p-1,y),(r+14*p-2,x),(r+14*p-3,w)]

/-- Lane `l` keeps its own sum where no lane is `2^p` below. -/
theorem kept (l : Nat) {p : Nat} (hp : 0 < p) (new old : Nat) :
    AluOp.apply .selp [new,old,ind (2^p-1 < l)] = if 2^p ≤ l then new else old := by
  have := Nat.two_pow_pos p
  rw [a_sel_ind]; exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

theorem kept_first (l new old : Nat) : AluOp.apply .selp [old,new,ind (l = 0)] = if 2^0 ≤ l then new else old := by
  rw [a_sel_ind]; split <;> split <;> first | rfl | omega

theorem hopped (h : Setup k d) {p x src out r s : Nat} {next : Nat → Tree} (hp : Nat.blt (pc+1) Site.length = true)
    (up : line pc = (none,.shfl .up out r (.reg src) (.imm (2^p)) (.imm 0) (.imm full)))
    (plus : line (pc+1) = (none,.alu add s [.reg out,.reg src])) (ha : b.lookup src = some x) (small : p < 5)
    (ne : (src == out || src == r || out == r) = false)
    (cont : ∀ f v z, Walk (env k d t) n (pc+2) (m+1) ((s,z)::(r,f)::(out,v)::b) (next ((if 2^p ≤ ln t then z else x)%2^32))) :
    Walk (env k d t) (n+2) pc m b (hop t pc p x next) := by
  have lt := Nat.blt_eq.mp hp
  simp only [Bool.or_eq_false_iff] at ne
  refine Walk.up h (Nat.blt_eq.mpr (by omega)) up (by simp [opd,ha]) (Nat.pow_lt_pow_right (by decide) small) fun u _ o ho => ?_
  rw [ho]
  exact Walk.calc h hp plus (by simp [vals,opd,List.lookup_cons,ne,ha]) rfl (add_total _ _) fun z => cont _ _ z

theorem doubled (h : Setup k d) (c p : Fin 5) {x y w o : Nat} (hx : bits w 0 32 = x%2^32) (hy : bits w 32 32 = y) (ho : o%2^32 = y)
    (low : b.all (fun z => z.1 < seen c - 7) = true) {next : Nat → Nat → Tree}
    (cont : ∀ x y w, x < 2^32 → y < 2^32 → bits w 0 32 = x → bits w 32 32 = y →
      Walk (env k d t) n (site c + 10*p.val + 10) (m+2) (halves (seen c) (p.val+1) x y w ++ (tests (seen c) (ln t) ++ b)) (next x y)) :
    Walk (env k d t) (n+10) (site c + 10*p.val) m (halves (seen c) p.val x o w ++ (tests (seen c) (ln t) ++ b))
      (hop t (site c + 10*p.val) p.val x fun x => hop t (site c + 10*p.val + 5) p.val y fun y => next x y) := by
  have ht := h.ofText t
  have cut (v : Nat) : v % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  have small : y < 2^32 := ho ▸ cut o
  have one (P : Prop) [Decidable P] (z : Nat) :
      bits (if P then AluOp.apply (.pack 32) [z,o] else w) 0 32 = (if P then z else x)%2^32 ∧
      bits (if P then AluOp.apply (.pack 32) [z,o] else w) 32 32 = y := by
    split
    · exact ⟨(unpacked z o).1,(unpacked z o).2.trans ho⟩
    · exact ⟨hx,hy⟩
  have two (P : Prop) [Decidable P] (z z' : Nat) :
      bits (if P then AluOp.apply (.pack 32) [(if P then z else x)%2^32,z'] else w) 0 32 = (if P then z else x)%2^32 ∧
      bits (if P then AluOp.apply (.pack 32) [(if P then z else x)%2^32,z'] else w) 32 32 = (if P then z' else y)%2^32 := by
    split
    · exact ⟨(unpacked _ _).1.trans (Nat.mod_mod _ _),(unpacked _ _).2⟩
    · exact ⟨hx,hy.trans (Nat.mod_eq_of_lt small).symm⟩
  have stop {L : Regs} {x y w : Nat} (x0 : x < 2^32) (y0 : y < 2^32) (h0 : bits w 0 32 = x) (h1 : bits w 32 32 = y)
      (high : (L.take 17).all (fun z => seen c - 4 ≤ z.1) = true) (tail : L.drop 17 = tests (seen c) (ln t) ++ b)
      (saved : Keeps L (halves (seen c) (p.val+1) x y w)) :
      Walk (env k d t) n (site c + 10*p.val + 10) (m+2) L (next x y) :=
    Walk.select 17 (seen c - 4) (cont x y w x0 y0 h0 h1) (by
      rw [List.all_append]
      refine Bool.and_eq_true_iff.mpr ⟨by fin_cases c <;> rfl,Walk.low_mono low (by omega)⟩) high tail saved
  fin_cases c <;> fin_cases p
  all_goals
    refine hopped h rfl rfl rfl rfl (by decide) rfl fun _ _ z => ?_
    refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (by
      first | exact kept_first _ _ _ | exact kept _ (p := 1) (by decide) _ _ | exact kept _ (p := 2) (by decide) _ _
            | exact kept _ (p := 3) (by decide) _ _ | exact kept _ (p := 4) (by decide) _ _) (Go.unpack ht rfl rfl rfl ?_))
    rw [(one _ z).1,(one _ z).2]
    refine hopped h rfl rfl rfl rfl (by decide) rfl fun _ _ z' => ?_
    refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (by
      first | exact kept_first _ _ _ | exact kept _ (p := 1) (by decide) _ _ | exact kept _ (p := 2) (by decide) _ _
            | exact kept _ (p := 3) (by decide) _ _ | exact kept _ (p := 4) (by decide) _ _) (Go.unpack ht rfl rfl rfl ?_))
    rw [(two _ z z').1,(two _ z z').2]
    exact stop (cut _) (cut _) (two _ z z').1 (two _ z z').2 rfl rfl ⟨rfl,rfl,rfl,trivial⟩

/-- The register with both of the lane's gates. -/
def gates : Fin 5 → Nat := fun c => [7416,7587,7786,7969,8176][c.val]

/-- From both gates to both sums and their powers. -/
theorem summed (h : Setup k d) (c : Fin 5) {w g g' : Nat} (hg : bits w 0 32 = g) (hg' : bits w 32 32 = g')
    (low : b.all (fun z => z.1 < seen c - 7) = true) (src : Keeps b ((gates c,w) :: tests (seen c) (ln t)))
    {next : Nat → Nat → Nat → Nat → Tree}
    (cont : ∀ x y v v' m, Walk (env k d t) n (site c + 54) m ((seen c+74,v')::(seen c+73,v)::(seen c+72,y)::(seen c+68,x)::b) (next x y v v')) :
    Walk (env k d t) (n+60) (site c - 6) m b
      (sums t (site c) g g' fun x y => Tree.approx .ex2 [x] fun v => Tree.approx .ex2 [y] fun v' => next x y v v') := by
  have ht := h.ofText t
  have cut (v : Nat) : v % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  have low' : (tests (seen c) (ln t) ++ b).all (fun z => z.1 < seen c - 7) = true := by
    rw [List.all_append,low,Bool.and_true]; fin_cases c <;> rfl
  have last {x y w m : Nat} : Walk (env k d t) (n+4) (site c + 50) m (halves (seen c) 5 x y w ++ (tests (seen c) (ln t) ++ b))
      (.ask (Tree.exchange t (site c+50) (x % 2^32) 31) fun u _ =>
        Tree.calc add [((u.ins 31).map Offer.arg).getD 0, y] fun y => Tree.approx .ex2 [x] fun v => Tree.approx .ex2 [y] fun v' => next x y v v') := by
    have stop {L : Regs} {y v v' m : Nat} (high : (L.take 8).all (fun z => seen c - 7 ≤ z.1) = true)
        (tail : L.drop 8 = tests (seen c) (ln t) ++ b)
        (saved : Keeps L [(seen c+74,v'),(seen c+73,v),(seen c+72,y),(seen c+68,x)]) :
        Walk (env k d t) n (site c + 54) m L (next x y v v') :=
      Walk.select 8 (seen c - 7) ((Walk.shadow src.2).mpr (cont x y v v' m)) low' high tail saved
    fin_cases c
    all_goals
      refine Walk.exchange h (j := 31) (good := true) (sh := 31) (bound := 31) (md := .idx) rfl rfl rfl (by simp [shflSrc]) fun u _ o ho => ?_
      rw [show u.ins 31 = some o from ho]
      refine Walk.calc h rfl rfl rfl rfl (add_total _ _) fun y => Walk.approx h rfl rfl rfl rfl fun v => Walk.approx h rfl rfl rfl rfl fun v' => ?_
      refine stop ?_ ?_ ?_
      exacts [rfl,rfl,⟨rfl,rfl,rfl,rfl,trivial⟩]
  have first {x y m : Nat} {L : Regs} (high : (L.take 7).all (fun z => seen c - 7 ≤ z.1) = true) (tail : L.drop 7 = b)
      (saved : Keeps L (halves (seen c) 0 x y (AluOp.apply (.pack 32) [x,y]))) :
      Walk (env k d t) (n+54) (site c) m L (scan t (site c) x (y%2^32) fun x y =>
        .ask (Tree.exchange t (site c+50) (x % 2^32) 31) fun u _ =>
          Tree.calc add [((u.ins 31).map Offer.arg).getD 0, y] fun y => Tree.approx .ex2 [x] fun v => Tree.approx .ex2 [y] fun v' => next x y v v') := by
    refine Walk.select (keep := halves _ _ _ _ _) 7 (seen c - 7) ((Walk.shadow src.2).mp ?_) low high tail saved
    refine doubled h c 0 (unpacked x y).1 (unpacked x y).2 rfl low fun x y w hx hy h0 h1 => ?_
    refine doubled h c 1 (h0.trans (Nat.mod_eq_of_lt hx).symm) h1 (Nat.mod_eq_of_lt hy) low fun x y w hx hy h0 h1 => ?_
    refine doubled h c 2 (h0.trans (Nat.mod_eq_of_lt hx).symm) h1 (Nat.mod_eq_of_lt hy) low fun x y w hx hy h0 h1 => ?_
    refine doubled h c 3 (h0.trans (Nat.mod_eq_of_lt hx).symm) h1 (Nat.mod_eq_of_lt hy) low fun x y w hx hy h0 h1 => ?_
    exact doubled h c 4 (h0.trans (Nat.mod_eq_of_lt hx).symm) h1 (Nat.mod_eq_of_lt hy) low fun x y w _ _ _ _ => last
  unfold sums log
  fin_cases c
  all_goals
    refine Go.unpack ht rfl rfl src.1 ?_
    rw [hg,hg']
    refine Walk.calc h rfl rfl rfl rfl (add_total _ _) fun _ => Walk.approx h rfl rfl rfl rfl fun x => ?_
    refine Walk.calc h rfl rfl rfl rfl (add_total _ _) fun _ => Walk.approx h rfl rfl rfl rfl fun y => ?_
    exact Go.alu ht rfl rfl rfl rfl rfl rfl (first rfl rfl ⟨rfl,rfl,rfl,trivial⟩)

end Output
end Lachesis.GatedDelta
