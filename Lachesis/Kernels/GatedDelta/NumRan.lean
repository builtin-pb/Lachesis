import Kernels.GatedDelta.Block

/-! # What a body leaves in its registers

`Ran` is a path through a list of actions, with the file that goes along it. Few registers are written twice, so the
last file `G` tells all: each line's equation holds in it, each load gave its numbers and each store took them. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch}


/-- The action of a line, `F` being the registers before it. -/
def Op.action (e : Env Nat Loc) (t : Thread k) (pc : Nat) (F : Nat → Nat) (o : Op) : Action := match Tree.op e t pc F (fun _ => .done) o with
  | .ask a _ => a
  | .done => { effect := fun _ _ _ _ => False }

/-- The registers after it. -/
def Op.next (e : Env Nat Loc) (F : Nat → Nat) (o : Op) (u : Told) (v : Pick) : Nat → Nat := match o with
  | .ld w _ ds | .gld w _ ds => over F (ds.zipIdx.map fun r => (r.1, values w u v r.2))
  | .fixed _ _ rs => over F rs
  | .wait _ _ r => over F [(r, 1)]
  | .tcLd _ _ _ _ ds => over F (ds.zip (tcValues ds.length u v))
  | .ldm _ _ ds => over F (ds.zipIdx.map fun r => (r.1, matrixWord u v r.2))
  | .dot width ds _ cs => over F (ds.zip (syncRegs ((syncWords e width (cs.map F) u v).getD [])))
  | .shfl lane _ x p => over F [(x, ((u.ins (Fin.ofNat 32 lane)).map Offer.arg).getD 0), (p, 1)]
  | _ => F

theorem Op.tree {e : Env Nat Loc} {t : Thread k} {pc : Nat} {F : Nat → Nat} {K : (Nat → Nat) → Tree} (o : Op) :
    Tree.op e t pc F K o = .ask (o.action e t pc F) fun u v => K (o.next e F u v) := by
  cases o <;> rfl

/-- The actions `as` as they went, an item for each: from the file `F` and the count of meetings `m` to `F'` and `m'`. -/
inductive Ran (e : Env Nat Loc) (t : Thread k) : Nat → (Nat → Nat) → List Code → List Tree.Item → Nat → (Nat → Nat) → Prop
  | nil {m : Nat} {F : Nat → Nat} : Ran e t m F [] [] m F
  | run {m m' : Nat} {F F₁ F' : Nat → Nat} {ps drop : List Nat} {as : List Code} {xs : List Tree.Item} {x : Tree.Item}
      (none : x.recd = ⟨[],[]⟩) (post : Post drop ps F F₁) (h : Ran e t m F₁ as xs m' F') : Ran e t m F (.run ps drop :: as) (x :: xs) m' F'
  | op {m' pc : Nat} {F F' : Nat → Nat} {o : Op} {as : List Code} {xs : List Tree.Item} {x : Tree.Item}
      (act : x.act = o.action e t pc F) (eff : (o.action e t pc F).effect x.m x.told x.pick x.recd) (good : x.Good)
      (h : Ran e t (x.m + (o.action e t pc F).meets) (o.next e F x.told x.pick) as xs m' F') : Ran e t x.m F (.op pc o :: as) (x :: xs) m' F'

/-- A finished path through the actions and then `K` has gone through both. -/
theorem Tree.Trace.ran {e : Env Nat Loc} {t : Thread k} {K : (Nat → Nat) → Tree} {n : Nat} {as : List Code} {m : Nat} {F : Nat → Nat} {xs : List Tree.Item}
    (p : Tree.Trace m (Tree.acts e t as F K) xs n .done) :
    ∃ xs₁ xs₂ m₁ F₁, xs = xs₁ ++ xs₂ ∧ Ran e t m F as xs₁ m₁ F₁ ∧ Tree.Trace m₁ (K F₁) xs₂ n .done := by
  induction as generalizing m F xs with
  | nil => exact ⟨[],xs,m,F,rfl,.nil,p⟩
  | cons a as ih =>
    cases a with
    | run ps drop =>
      cases p with
      | cons h eff good rest =>
        obtain ⟨xs₁,xs₂,m₁,F₁,rfl,h1,h2⟩ := ih rest
        exact ⟨_::xs₁,xs₂,m₁,F₁,rfl,.run eff.1 eff.2 h1,h2⟩
    | op pc o =>
      rw [Tree.acts,o.tree] at p
      cases p with
      | cons h eff good rest =>
        obtain ⟨xs₁,xs₂,m₁,F₁,rfl,h1,h2⟩ := ih rest
        exact ⟨_::xs₁,xs₂,m₁,F₁,rfl,.op h eff good h1,h2⟩

/-- The registers that a list writes. -/
noncomputable def Op.outs : Op → List Nat
  | .ld _ _ ds | .gld _ _ ds | .tcLd _ _ _ _ ds | .ldm _ _ ds | .dot _ ds _ _ => ds
  | .fixed _ _ rs => rs.map Prod.fst
  | .wait _ _ r => [r]
  | .shfl _ _ x p => [x,p]
  | _ => []
noncomputable def Code.outs : Code → List Nat
  | .run ps _ => ps.flatMap out
  | .op _ o => o.outs

theorem over_not {F : Nat → Nat} {l : Regs} {r : Nat} (h : r ∉ l.map Prod.fst) : over F l r = F r := by
  have : l.reverse.lookup r = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    refine bne_iff_ne.mpr fun e => h ?_
    rw [e]; exact List.mem_map_of_mem (List.mem_reverse.mp hp)
  rw [over,this]; rfl

theorem Op.next_not {e : Env Nat Loc} {F : Nat → Nat} {o : Op} {u : Told} {v : Pick} {r : Nat} (h : r ∉ o.outs) : o.next e F u v r = F r := by
  cases o
  case st | gst | arrive | fence | bar | barWarp | tcWait | regs | alloc | relinquish | dealloc | tcSt | stm => rfl
  all_goals refine over_not fun h' => h ?_
  all_goals obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h'
  case ld => obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact List.fst_mem_of_mem_zipIdx (l := ‹List Nat›) hq
  case gld => obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact List.fst_mem_of_mem_zipIdx (l := ‹List Nat›) hq
  case ldm => obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact List.fst_mem_of_mem_zipIdx (l := ‹List Nat›) hq
  case tcLd => exact (List.of_mem_zip (a := p.1) (b := p.2) hp).1
  case dot => exact (List.of_mem_zip (a := p.1) (b := p.2) hp).1
  all_goals simp_all [Op.outs]
  all_goals first | exact ⟨_,hp⟩ | (rcases hp with rfl | rfl <;> simp)

/-- What a list does not write it leaves. -/
theorem Ran.keeps {e : Env Nat Loc} {t : Thread k} {m m' : Nat} {F G : Nat → Nat} {as : List Code} {xs : List Tree.Item} (h : Ran e t m F as xs m' G)
    {r : Nat} (hr : r ∉ as.flatMap Code.outs) : G r = F r := by
  induction h with
  | nil => rfl
  | run _ post _ ih =>
    rw [List.flatMap_cons,List.mem_append,not_or] at hr
    exact (ih hr.2).trans (post.2 r fun p hp ho => hr.1 (List.mem_flatMap.mpr ⟨p,hp,ho⟩))
  | op _ _ _ _ ih =>
    rw [List.flatMap_cons,List.mem_append,not_or] at hr
    exact (ih hr.2).trans (Op.next_not hr.1)

/-- An action of the list, with the file before it: that and the file after it differ from the last only in what is written from there on. -/
theorem Ran.at_ {e : Env Nat Loc} {t : Thread k} {m m' : Nat} {F G : Nat → Nat} {as bs : List Code} {xs : List Tree.Item} {pc : Nat} {o : Op}
    (h : Ran e t m F (as ++ .op pc o :: bs) xs m' G) :
    ∃ F₁ x, xs[as.length]? = some x ∧ x.act = o.action e t pc F₁ ∧ (o.action e t pc F₁).effect x.m x.told x.pick x.recd ∧ x.Good ∧
      (∀ r ∉ (Code.op pc o :: bs).flatMap Code.outs, F₁ r = G r) ∧ ∀ r ∉ bs.flatMap Code.outs, o.next e F₁ x.told x.pick r = G r := by
  induction as generalizing m F xs with
  | nil =>
    have keep := fun r hr => (h.keeps (r := r) hr).symm
    cases h with
    | op act eff good rest => exact ⟨F,_,rfl,act,eff,good,keep,fun r hr => (rest.keeps hr).symm⟩
  | cons a as ih =>
    cases h with
    | run _ _ rest => exact ih rest
    | op _ _ _ rest => exact ih rest

/-- The lines of a stretch of the list, in the file that it leaves. -/
theorem Ran.lines {e : Env Nat Loc} {t : Thread k} {m m' : Nat} {F G : Nat → Nat} {as bs : List Code} {xs : List Tree.Item} {ps drop : List Nat}
    (h : Ran e t m F (as ++ .run ps drop :: bs) xs m' G) :
    ∃ F₁, (∀ p ∈ ps, p ∉ drop → eqAt F₁ p) ∧ ∀ r ∉ bs.flatMap Code.outs, F₁ r = G r := by
  induction as generalizing m F xs with
  | nil =>
    cases h with
    | run _ post rest => exact ⟨_,post.1,fun r hr => (rest.keeps hr).symm⟩
  | cons a as ih =>
    cases h with
    | run _ _ rest => exact ih rest
    | op _ _ _ rest => exact ih rest

/-! ## The last file tells all -/

/-- The registers whose numbers an action takes. -/
def Op.reads : Op → List Nat
  | .st _ _ rs | .gst _ _ rs | .tcSt _ _ _ _ rs | .stm _ _ rs => rs
  | .dot _ _ ab cs => ab ++ cs
  | .shfl _ r _ _ => [r]
  | _ => []

theorem Op.action_congr {e : Env Nat Loc} {t : Thread k} {pc : Nat} {F G : Nat → Nat} {o : Op} (h : ∀ r ∈ o.reads, F r = G r) :
    o.action e t pc F = o.action e t pc G := by
  have m {l : List Nat} (h : ∀ r ∈ l, F r = G r) : l.map F = l.map G := List.map_congr_left h
  cases o
  case st | gst | tcSt | stm => have h := m h; simp only [Op.reads] at h; simp only [Op.action,Tree.op,h]
  case dot => simp only [Op.action,Tree.op,m fun r hr => h r (List.mem_append_left _ hr),m fun r hr => h r (List.mem_append_right _ hr)]
  case shfl => simp only [Op.action,Tree.op,h _ (.head _)]
  all_goals rfl

/-- A list without its places in memory: the lines of a stretch with those it leaves out, or the registers that an action takes; and what is written. -/
structure Stretch where
  ps : List Nat := []
  drop : List Nat := []
  reads : List Nat := []
  outs : List Nat

noncomputable def Code.shape : Code → Stretch
  | .run ps drop => { ps, drop, outs := ps.flatMap out }
  | .op _ o => { reads := o.reads, outs := o.outs }

/-- No register that a line or an action uses is written again later, but for the lines `bad`. With it the mask of the registers written. -/
noncomputable def settle (bad : List Nat) : List Stretch → Bool × Nat
  | [] => (true,0)
  | s :: l =>
    let (ok,M) := settle bad l
    (ok && (s.ps.all fun q => bad.contains q || !s.drop.contains q && (lineOut (line q).2 ++ lineIn (line q).2).all fun r => !bit M r) &&
      ((s.reads ++ if s.ps.isEmpty then s.outs else []).all fun r => !bit M r) && s.reads.all fun r => !s.outs.contains r, bits1 s.outs M)

theorem settle_mask {bad : List Nat} {as : List Code} {r : Nat} (h : bit (settle bad (as.map Code.shape)).2 r = false) : r ∉ as.flatMap Code.outs := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,settle,bit_eq,← Bool.not_eq_true,bits1_bit,not_or] at h
    rw [List.flatMap_cons,List.mem_append,not_or]
    refine ⟨fun hr => h.2 ?_,ih (by rw [bit_eq,← Bool.not_eq_true]; exact h.1)⟩
    cases a <;> exact hr

theorem eqAt_congr {F G : Nat → Nat} {q : Nat} (h : ∀ r ∈ lineOut (line q).2 ++ lineIn (line q).2, F r = G r) (hF : eqAt F q) : eqAt G q := by
  unfold eqAt at hF ⊢
  generalize (line q).2 = i at h hF ⊢
  have lk {a : Src Nat} (ha : ∀ r ∈ srcRegs a, F r = G r) : look F a = look G a := by
    cases a <;> first | rfl | (simp only [look]; rw [ha _ (.head _)])
  have mp {as : List (Src Nat)} (ha : ∀ r ∈ as.flatMap srcRegs, F r = G r) : as.map (look F) = as.map (look G) :=
    List.map_congr_left fun a m => lk fun r hr => ha r (List.mem_flatMap.mpr ⟨a,m,hr⟩)
  split at hF
  · rw [← mp fun r hr => h r (List.mem_append_right _ hr),← h _ (List.mem_append_left _ (.head _))]; exact hF
  · rw [← mp fun r hr => h r (List.mem_append_right _ hr),← h _ (List.mem_append_left _ (.head _))]; exact hF
  · rw [← lk fun r hr => h r (List.mem_append_right _ hr),← h _ (List.mem_append_left _ (.head _)),← h _ (List.mem_append_left _ (.tail _ (.head _)))]; exact hF
  · trivial

/-- **In the last file each line's equation holds.** -/
theorem Ran.steady {e : Env Nat Loc} {t : Thread k} {bad : List Nat} {m m' : Nat} {F G : Nat → Nat} {as : List Code} {xs : List Tree.Item}
    (h : Ran e t m F as xs m' G) (ok : (settle bad (as.map Code.shape)).1 = true) :
    ∀ q ∈ (as.map Code.shape).flatMap Stretch.ps, q ∉ bad → eqAt G q := by
  induction h with
  | nil => simp
  | run _ post rest ih =>
    rw [List.map_cons,settle] at ok
    simp only [Bool.and_eq_true] at ok
    intro q hq nb
    rw [List.map_cons,List.flatMap_cons,List.mem_append] at hq
    rcases hq with hq | hq
    · have c := List.all_eq_true.mp ok.1.1.2 q hq
      rw [Bool.or_eq_true,Bool.and_eq_true] at c
      have c := c.resolve_left (by simpa using nb)
      refine eqAt_congr (fun r hr => ?_) (post.1 q hq (by simpa [Code.shape] using c.1))
      exact (rest.keeps (settle_mask (by simpa using List.all_eq_true.mp c.2 r hr))).symm
    · exact ih ok.1.1.1 q hq nb
  | op _ _ _ rest ih =>
    rw [List.map_cons,settle] at ok
    simp only [Bool.and_eq_true] at ok
    intro q hq nb
    exact ih ok.1.1.1 q (by simpa [Code.shape] using hq) nb

theorem Op.action_meets {e : Env Nat Loc} {t : Thread k} {pc : Nat} {F : Nat → Nat} (o : Op) : (o.action e t pc F).meets = o.meets := by
  cases o <;> rfl

/-- **Each action is one on the last file**, and what it gives is there. -/
theorem Ran.acted {e : Env Nat Loc} {t : Thread k} {bad : List Nat} {m m' : Nat} {F G : Nat → Nat} {as : List Code} {xs : List Tree.Item}
    (h : Ran e t m F as xs m' G) (ok : (settle bad (as.map Code.shape)).1 = true) {i pc : Nat} {o : Op} (hi : as[i]? = some (.op pc o)) :
    ∃ x F₁, xs[i]? = some x ∧ x.m = m + meets (as.take i) ∧ x.act = o.action e t pc G ∧ (o.action e t pc G).effect x.m x.told x.pick x.recd ∧ x.Good ∧
      (∀ r ∈ o.reads, F₁ r = G r) ∧ ∀ r ∈ o.outs, o.next e F₁ x.told x.pick r = G r := by
  induction h generalizing i with
  | nil => simp at hi
  | run _ post rest ih =>
    rw [List.map_cons,settle] at ok
    simp only [Bool.and_eq_true] at ok
    cases i with
    | zero => cases hi
    | succ i =>
      obtain ⟨x,F₁,h1,h2,h3⟩ := ih ok.1.1.1 (i := i) hi
      exact ⟨x,F₁,h1,by simpa [meets,Code.meets] using h2,h3⟩
  | @op m' pc F F' o as xs x act eff good rest ih =>
    rw [List.map_cons,settle] at ok
    simp only [Bool.and_eq_true] at ok
    cases i with
    | zero =>
      cases hi
      have clear := fun r hr => (rest.keeps (settle_mask (r := r) (by simpa using List.all_eq_true.mp ok.1.2 r hr))).symm
      have same : ∀ r ∈ o.reads, F r = F' r := fun r hr => by
        rw [← clear r (List.mem_append_left _ hr)]
        exact (Op.next_not (by simpa [Code.shape] using List.all_eq_true.mp ok.2 r hr)).symm
      have e1 := Op.action_congr (e := e) (t := t) (pc := pc) same
      refine ⟨x,F,rfl,by simp [meets],act.trans e1,e1 ▸ eff,good,same,fun r hr => clear r (List.mem_append_right _ (by simpa [Code.shape] using hr))⟩
    | succ i =>
      obtain ⟨y,F₁,h1,h2,h3⟩ := ih ok.1.1.1 (i := i) hi
      refine ⟨y,F₁,h1,?_,h3⟩
      rw [h2,Op.action_meets,List.take_succ_cons]
      simp [meets,Code.meets,Nat.add_assoc]

theorem Ran.length {e : Env Nat Loc} {t : Thread k} {m m' : Nat} {F G : Nat → Nat} {as : List Code} {xs : List Tree.Item} (h : Ran e t m F as xs m' G) : xs.length = as.length := by
  induction h with
  | nil => rfl
  | run _ _ _ ih | op _ _ _ _ ih => simp [ih]

/-- A stretch makes no record. -/
theorem Ran.still {e : Env Nat Loc} {t : Thread k} {m m' : Nat} {F G : Nat → Nat} {as : List Code} {xs : List Tree.Item} (h : Ran e t m F as xs m' G) {q : Nat} {ps drop : List Nat}
    (hq : as[q]? = some (.run ps drop)) : ∃ x, xs[q]? = some x ∧ x.recd = ⟨[],[]⟩ := by
  induction h generalizing q with
  | nil => simp at hq
  | run none _ _ ih =>
    cases q with
    | zero => exact ⟨_,rfl,none⟩
    | succ q => exact ih (q := q) hq
  | op _ _ _ _ ih =>
    cases q with
    | zero => cases hq
    | succ q => exact ih (q := q) hq

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Tree.Trace.ran
#print axioms Lachesis.GatedDelta.Ran.at_
#print axioms Lachesis.GatedDelta.Ran.lines
#print axioms Lachesis.GatedDelta.Ran.steady
#print axioms Lachesis.GatedDelta.Ran.acted
