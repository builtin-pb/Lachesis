import Kernels.GatedDelta.Spell

/-! # A list of actions spells the cues that its lines are given -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n pc m : Nat} {M : List Label} {S : List Line} {note : Nat → Option Cue}

/-- What a line says at a meeting. -/
def Code.label (i n : Nat) : Code → Option Label
  | .op pc (.ldm ..) | .op pc (.stm ..) => some (some (false,i,n,pc))
  | .op pc .barWarp => some (some (true,i,n,pc))
  | .op _ o => if o.meets = 1 then some none else none
  | .run .. => none

def labels (i n : Nat) (as : List Code) : List Label := as.filterMap (Code.label i n)

/-- The cues of the lines that have one. -/
def Code.cue (note : Nat → Option Cue) : Code → Option Cue
  | .op pc _ => note pc
  | .run .. => none

def cues (note : Nat → Option Cue) (as : List Code) : List Cue := as.filterMap (Code.cue note)

theorem labels_append {as bs : List Code} : labels i n (as ++ bs) = labels i n as ++ labels i n bs := List.filterMap_append
theorem cues_append {as bs : List Code} : cues note (as ++ bs) = cues note as ++ cues note bs := List.filterMap_append

/-- Four bytes, or as many as an element has, at each of the thread's own runs, no two of them meeting. -/
def Own.Clear (p n pc : Nat) : Prop := (spans p n pc).Pairwise fun a b => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

/-- The cue of a line is right: it says what the operation does. A line without one does nothing that counts. -/
def Cued (t : Thread k) (i n pc : Nat) : Option Cue → Op → Prop
  | none, .fence _ | none, .tcWait _ | none, .regs | none, .dot .. | none, .shfl .. => True
  | none, .gld _ ls _ | none, .gst _ ls _ | none, .fixed _ ls _ => ∀ l ∈ ls.flatten, ¬Seen l
  | some c, .wait x ph _ => ∃ pos ch b j u, c = ⟨pos,.wait ch b j u,[]⟩ ∧ x = ch.word b (n+j) ∧ ph = ch.turn i (n+j) u + if b then 0 else 1
  | some c, .arrive x ph p _ => ∃ pos ch b j u s, c = ⟨pos,.tell ch b j u s none,[]⟩ ∧ x = ch.word b (n+j) ∧ ph = ch.turn i (n+j) u ∧ p = s.of t
  | some c, .fence f => ∃ pos, c = ⟨pos,.fence f,[]⟩
  | some c, .barWarp => c = ⟨pc,.warp pc,[]⟩
  | some c, .bar x => ∃ pos, c = ⟨pos,.bar x,[]⟩
  | some c, .tcWait f => ∃ pos, c = ⟨pos,.join (.tc f),[]⟩
  | some c, .ld w o ds => ∃ pos us, c = ⟨pos,.none,us⟩ ∧ (∀ u ∈ us, (u.write || u.alloc) = false) ∧ ∃ u ∈ us, u.how = none ∧ u.operand = none ∧ ∀ l ∈ (cells t.1 w o ds.length).flatten, u.Cells t n l
  | some c, .st w o srcs => ∃ pos u, c = ⟨pos,.none,[u]⟩ ∧ (u.part = .own pc ∧ u.how = none ∧ u.operand = none ∧ (u.write && !u.alloc) = true) ∧ Own.op t.2 n pc = some (.st w o srcs)
  | some c, .ldm tr o ds => ∃ pos us, c = ⟨pos,.none,us⟩ ∧ (∀ u ∈ us, (u.write || u.alloc) = false) ∧ (∃ u ∈ us, u.part = .own pc ∧ u.how = none ∧ u.operand = none) ∧
      Own.op t.2 n pc = some (.ldm tr o ds) ∧ Tree.Spells.Fit t n pc
  | some c, .stm tr o srcs => ∃ pos u, c = ⟨pos,.none,[u]⟩ ∧ (u.part = .own pc ∧ u.how = none ∧ u.operand = none ∧ (u.write && !u.alloc) = true) ∧
      Own.op t.2 n pc = some (.stm tr o srcs) ∧ Tree.Spells.Fit t n pc ∧ Own.Clear t.2 n pc
  | some c, .tcLd sh half row col ds => ∃ pos us, c = ⟨pos,.none,us⟩ ∧ (∀ u ∈ us, (u.write || u.alloc) = false) ∧
      ∃ u ∈ us, u.how = some .tcLd ∧ u.operand = some .tmem ∧ ∀ l ∈ tcSpan t sh ds.length half row col, u.Cells t n l
  | some c, .tcSt sh half row col srcs => ∃ pos u, c = ⟨pos,.none,[u]⟩ ∧ (u.how = some .tcSt ∧ u.operand = none ∧ (u.write && !u.alloc) = true) ∧
      (∀ l, u.Cells t n l ↔ l ∈ tcSpan t sh srcs.length half row col) ∧ (tcSpan t sh srcs.length half row col).Nodup
  | _, _ => False

theorem Tree.Spells.acts (h : Setup k d) {as : List Code} (fine : ∀ pc o, Code.op pc o ∈ as → Cued t i n pc (note pc) o) {K : (Nat → Nat) → Tree}
    (sub : ∀ F, Spells t M S (K F)) : ∀ F, Spells t (labels i n as ++ M) ((cues note as).map (fun c => (i,n,c)) ++ S) (Tree.acts (env k d t) t as F K) := by
  induction as with
  | nil => exact sub
  | cons a as ih =>
    intro F
    replace ih := ih fun pc o hm => fine pc o (.tail _ hm)
    cases a with
    | run ps drop =>
      exact .idle (.calm rfl) (fun _ _ _ _ e _ _ _ => ⟨rfl,by rw [show _ = _ from e.1]; simp [Rec.touches]⟩) fun _ _ _ => ih _
    | op pc o =>
      have f := fine pc o (.head _)
      have skip {x : Option Label} (hx : Code.label i n (.op pc o) = x) : labels i n (.op pc o :: as) = x.toList ++ labels i n as := by
        rw [labels,List.filterMap_cons,hx]; cases x <;> rfl
      have cskip {x : Option Cue} (hx : note pc = x) : cues note (.op pc o :: as) = x.toList ++ cues note as := by
        rw [cues,List.filterMap_cons,show Code.cue note (.op pc o) = x from hx]; cases x <;> rfl
      have no : ∀ {M : List Label}, ∀ x ∈ (none :: M : List Label).head?, x = none := by rintro _ _ ⟨⟩; rfl
      generalize hc : note pc = c at f
      rw [cskip hc,skip rfl]
      cases c with
      | none =>
        cases o <;> try exact f.elim
        case fence => exact .fence' (ih _)
        case tcWait => exact .meet no (by simp [Ev.fp]) fun _ _ => ih _
        case regs =>
          refine .meet no (fun u v e he => ?_) fun _ _ => ih _
          obtain rfl : e = _ := by simpa using he
          exact ⟨by simp,fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact id⟩
        case gld => exact .reads f fun _ _ => ih _
        case gst => exact .stores f (ih _)
        case fixed => exact .fixed f (ih _)
        case dot => exact .meet no (by simp) fun _ _ => ih _
        case shfl => exact .meet no (by simp) fun _ _ => ih _
      | some c =>
        cases o <;> try exact f.elim
        case ld => obtain ⟨pos,us,rfl,hr,hu⟩ := f; exact .read hr hu fun _ _ => ih _
        case st w o srcs =>
          obtain ⟨pos,u,rfl,hu,op⟩ := f
          exact .store hu.2 (by simp [cells]) (own_run hu.1 (by simp only [Own.spans,Own.addr,op])) cells_apart (ih _)
        case wait => obtain ⟨pos,ch,b,j,u,rfl,rfl,rfl⟩ := f; exact .wait (ih _)
        case arrive => obtain ⟨pos,ch,b,j,u,s,rfl,rfl,rfl,rfl⟩ := f; exact .arrive (ih _)
        case fence => obtain ⟨pos,rfl⟩ := f; exact .fence (ih _)
        case bar => obtain ⟨pos,rfl⟩ := f; exact .bars no (ih _)
        case barWarp => obtain rfl := f; exact .warp (ih _)
        case tcWait => obtain ⟨pos,rfl⟩ := f; exact .join no (ih _)
        case tcLd => obtain ⟨pos,us,rfl,hr,hu⟩ := f; exact .tcLd no hr hu fun _ _ => ih _
        case tcSt => obtain ⟨pos,u,rfl,hu,hc,nd⟩ := f; exact .tcSt no hu (by simp [tcSpan]) hc nd (ih _)
        case ldm => obtain ⟨pos,us,rfl,hr,⟨u,hu,hp⟩,op,fit⟩ := f; exact .ldm h op fit hr hu hp fun _ _ => ih _
        case stm => obtain ⟨pos,u,rfl,hu,op,fit,cl⟩ := f; exact .stm h op fit (by simp) cl hu (ih _)

/-! ## A block whose cues are named by their lines -/

/-- The cue of a line in a block. -/
def noted (B : List Cue) (pc : Nat) : Option Cue := B.find? fun c => Nat.beq c.pos pc

/-- The lines that make records. -/
def Code.lines (as : List Code) : List Nat := as.filterMap fun | .op pc _ => some pc | .run .. => none

private theorem kept (note : Nat → Option Cue) : ∀ {B : List Cue} {P : List Nat}, List.Sublist (B.map Cue.pos) P → P.Pairwise (· < ·) → (∀ c ∈ B, note c.pos = some c) →
    (∀ pc ∈ P, pc ∉ B.map Cue.pos → note pc = none) → P.filterMap note = B := by
  intro B P sub
  generalize hx : B.map Cue.pos = X at sub
  induction sub generalizing B with
  | slnil => intro _ _ _; obtain rfl := List.map_eq_nil_iff.mp hx; rfl
  | @cons X P a sub ih =>
    subst hx
    intro sorted h1 h2
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp sorted
    have out : a ∉ B.map Cue.pos := fun h => Nat.lt_irrefl _ (lt a (sub.subset h))
    rw [List.filterMap_cons,h2 a (.head _) out]
    exact ih rfl sorted h1 fun pc h => h2 pc (.tail _ h)
  | @cons_cons X P a sub ih =>
    intro sorted' h1 h2
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp sorted'
    clear sorted'
    cases B with
    | nil => cases hx
    | cons c B =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hx
      rw [List.filterMap_cons,h1 c (.head _)]
      refine congrArg _ (ih rfl sorted (fun x hx => h1 x (.tail _ hx)) fun pc h ho => h2 pc (.tail _ h) fun hm => ?_)
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Nat.lt_irrefl _ (lt _ h)
      · exact ho hm

/-- The lines `P` of a list have the block's cues, all of them and in its order. -/
theorem cues_eq {as : List Code} {B : List Cue} {P Q : List Nat} (hP : Code.lines as = P) (hQ : B.map Cue.pos = Q)
    (ok : (List.isSublist Q P && (P.zip P.tail).all fun x => Nat.blt x.1 x.2) = true) : cues (noted B) as = B := by
  rw [Bool.and_eq_true,List.isSublist_iff_sublist] at ok
  have e : cues (noted B) as = P.filterMap (noted B) := by
    rw [← hP]
    unfold cues Code.lines
    rw [List.filterMap_filterMap]
    refine congrArg (fun f => as.filterMap f) (funext fun a => ?_)
    cases a <;> rfl
  have up : P.Pairwise (· < ·) := by
    refine List.isChain_iff_pairwise.mp ?_
    have h := ok.2
    clear e ok hP
    induction P with
    | nil => exact .nil
    | cons a P ih =>
      cases P with
      | nil => exact .singleton _
      | cons b P =>
        simp only [List.tail_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at h
        exact .cons_cons h.1 (ih h.2)
  rw [e]
  have nd : (B.map Cue.pos).Nodup := (hQ.symm ▸ ok.1 : List.Sublist (B.map Cue.pos) P).nodup (up.imp Nat.ne_of_lt)
  refine kept _ (hQ.symm ▸ ok.1) up (fun c hc => ?_) fun pc _ hn => ?_
  · unfold noted
    cases hf : B.find? fun x => Nat.beq x.pos c.pos with
    | none => exact absurd (List.find?_eq_none.mp hf c hc) (by simp)
    | some x =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 : x.pos = c.pos := Nat.eq_of_beq_eq_true (by simpa using List.find?_some hf)
      exact congrArg _ (List.inj_on_of_nodup_map nd h1 hc h2)
  · exact List.find?_eq_none.mpr fun c hc h => hn (List.mem_map.mpr ⟨c,hc,Nat.eq_of_beq_eq_true h⟩)

/-! ## The cues of single lines -/

/-- Every line of a list has a cue that is right. -/
def Cueds (t : Thread k) (i n : Nat) (note : Nat → Option Cue) : List Code → Prop
  | [] => True
  | .run .. :: as => Cueds t i n note as
  | .op pc o :: as => Cued t i n pc (note pc) o ∧ Cueds t i n note as

theorem Cueds.fine {as : List Code} (h : Cueds t i n note as) : ∀ pc o, Code.op pc o ∈ as → Cued t i n pc (note pc) o := by
  induction as with
  | nil => nofun
  | cons a as ih =>
    intro pc o hm
    cases a with
    | run => rcases List.mem_cons.mp hm with h' | h'; exact nomatch h'; exact ih h pc o h'
    | op => rcases List.mem_cons.mp hm with h' | h'; · cases h'; exact h.1
            exact ih h.2 pc o h'

theorem Cueds.append {as bs : List Code} (h : Cueds t i n note as) (h' : Cueds t i n note bs) : Cueds t i n note (as ++ bs) := by
  induction as with
  | nil => exact h'
  | cons a as ih =>
    cases a with
    | run => exact ih h
    | op => exact ⟨h.1,ih h.2⟩

namespace Cued
variable {c : Option Cue} {pos j u v w o z r : Nat} {x : Channel} {b : Bool} {s : Seat} {zn : Zone} {ds : List Nat} {sh : TcShape} {half row col : Nat}

theorem take (e : c = some ⟨pos,.wait x b j u,[]⟩) : Cued t i n pc c (Inverse.hold x b i (n+j) u r) := by subst e; exact ⟨_,_,_,_,_,rfl,rfl,rfl⟩
theorem give {p : Nat} (e : c = some ⟨pos,.tell x b j u s none,[]⟩) (hp : p = s.of t) : Cued t i n pc c (Inverse.tell x b i (n+j) u p r) := by subst e; exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,hp⟩
theorem seat : t.2.val = Seat.of t .thread := (Nat.div_add_mod _ _).symm
theorem fence {f : Fence} (e : c = some ⟨pos,.fence f,[]⟩) : Cued t i n pc c (.fence f) := by subst e; exact ⟨_,rfl⟩
theorem warp (e : c = some ⟨pc,.warp pc,[]⟩) : Cued t i n pc c .barWarp := by subst e; exact rfl
theorem bar {y : Bar} (e : c = some ⟨pos,.bar y,[]⟩) : Cued t i n pc c (.bar y) := by subst e; exact ⟨_,rfl⟩
theorem join {f : Bool} (e : c = some ⟨pos,.join (.tc f),[]⟩) : Cued t i n pc c (.tcWait f) := by subst e; exact ⟨_,rfl⟩

theorem cells_mem {c w o z : Nat} {l : Loc} (h : l ∈ (cells c w o z).flatten) : ∃ b < w*z, l = sm c (o+b) := by
  obtain ⟨_,hx,hl⟩ := List.mem_flatten.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at ha hb
  refine ⟨a*w+b,?_,by rw [Nat.add_assoc]⟩
  have : (a+1)*w ≤ z*w := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul] at this
  rw [Nat.mul_comm w z]; omega

/-- A read somewhere in a stage. -/
theorem any {us : List Use} (e : c = some ⟨pos,.none,us⟩) (hr : ∀ u ∈ us, (u.write || u.alloc) = false) (hu : ({ zone := zn, j := j } : Use) ∈ us) (hz : zn.tensor = false)
    (lo : zn.base + zn.size * ((n+j) % zn.depth) ≤ o) (hi : o + w*ds.length ≤ zn.base + zn.size * ((n+j) % zn.depth) + zn.size) : Cued t i n pc c (.ld w o ds) := by
  subst e
  refine ⟨_,_,rfl,hr,_,hu,rfl,rfl,fun l hl => ?_⟩
  obtain ⟨b,hb,rfl⟩ := cells_mem hl
  unfold Use.Cells
  simp only [hz,Bool.false_eq_true,ite_false]
  exact ⟨_,⟨by omega,by omega⟩,rfl⟩

theorem ld (e : c = some ⟨pos,.none,[{ zone := zn, j := j, part := .own pc }]⟩) (op : Own.op t.2 n pc = some (.ld w o ds)) : Cued t i n pc c (.ld w o ds) := by
  subst e
  exact ⟨_,_,rfl,by simp,_,.head _,rfl,rfl,fun l hl => (Tree.Spells.own_run rfl (by simp only [Own.spans,Own.addr,op]) l).mpr hl⟩
theorem st (e : c = some ⟨pos,.none,[{ zone := zn, j := j, part := .own pc, write := true }]⟩) (op : Own.op t.2 n pc = some (.st w o ds)) : Cued t i n pc c (.st w o ds) := by
  subst e; exact ⟨_,_,rfl,⟨rfl,rfl,rfl,rfl⟩,op⟩
theorem ldm {tr : Bool} (e : c = some ⟨pos,.none,[{ zone := zn, j := j, part := .own pc }]⟩) (op : Own.op t.2 n pc = some (.ldm tr o ds)) (fit : Tree.Spells.Fit t n pc) : Cued t i n pc c (.ldm tr o ds) := by
  subst e; exact ⟨_,_,rfl,by simp,⟨_,.head _,rfl,rfl,rfl⟩,op,fit⟩
theorem stm {tr : Bool} (e : c = some ⟨pos,.none,[{ zone := zn, j := j, part := .own pc, write := true }]⟩) (op : Own.op t.2 n pc = some (.stm tr o ds)) (fit : Tree.Spells.Fit t n pc) (clear : Own.Clear t.2 n pc) :
    Cued t i n pc c (.stm tr o ds) := by
  subst e; exact ⟨_,_,rfl,⟨rfl,rfl,rfl,rfl⟩,op,fit,clear⟩

theorem span_nodup (hs : sh ≠ .s16x64b) : (tcSpan t sh z half row col).Nodup := by
  refine List.Nodup.map_on (fun a _ b _ e => ?_) List.nodup_range
  simp only [tcCell,Loc.cell.injEq,true_and] at e
  cases sh <;> simp only [TcShape.off,tcColumn] at e <;> first | exact (hs rfl).elim | (split_ifs at e <;> omega) | omega

theorem tcLd (e : c = some ⟨pos,.none,[{ zone := zn, j := j, part := .span sh ds.length half row col, how := some .tcLd, operand := some .tmem }]⟩) : Cued t i n pc c (.tcLd sh half row col ds) := by
  subst e; exact ⟨_,_,rfl,by simp,_,.head _,rfl,rfl,fun _ h => h⟩
theorem tcSt (e : c = some ⟨pos,.none,[{ zone := zn, j := j, part := .span sh ds.length half row col, how := some .tcSt, write := true }]⟩) (hs : sh ≠ .s16x64b) :
    Cued t i n pc c (.tcSt sh half row col ds) := by
  subst e; exact ⟨_,_,rfl,⟨rfl,rfl,rfl⟩,fun _ => Iff.rfl,span_nodup hs⟩
end Cued

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Tree.Spells.acts
