import Proofs.Exist.Stalls
import Proofs.Exist.Resources
import Proofs.Exist.Serial
import Proofs.Kit.Loops

/-!
# Poll attempts and memory

During a batch of failed first attempts, a CAS can replace bytes by
an object from another byte of its footprint. A loop's exit
can still answer only if all its bytes were numbers or leftovers to
begin with, and then the number read has not changed. An answering
object in an mbarrier query came from within the same eight bytes by
alignment. Both facts compose over the batch.
-/

namespace Lachesis.Exist

open Lachesis.Realizable (retry)

namespace Poll

variable {Th Cta Clu L R : Type} [DecidableEq L]
  {P : Prog Th Cta Clu L R} {M N A : Mem L} {fp : List L} {v : Val}

/-- Use one fixed choice per numeric slice, but permit any object
among the sources, for example one that answers a parity query. -/
def Choice (M : Mem L) (fp : List L) (v : Val) : Prop :=
  (∃ l ∈ fp, (M l).2.obj ∧ v = (M l).2) ∨
  (¬∃ l ∈ fp, (M l).2.obj) ∧
    ∃ n, v = .num n ∧ n < 2 ^ (8 * fp.length) ∧ ∀ i l, fp[i]? = some l → M.digit 8 l = bits n (8 * i) 8

theorem pick (bytes : ∀ l ∈ fp, Byte P l) :
    ∃ v, Mem.Read P.space M fp v ∧ Choice M fp v := by
  by_cases h : ∃ l ∈ fp, (M l).2.obj
  · obtain ⟨l,hl,ho⟩ := h
    exact ⟨_,Mem.read_obj hl ho,.inl ⟨l,hl,ho,rfl⟩⟩
  obtain ⟨n,hb,hn,hbits⟩ := Mem.pick_small (fun l hl => (bytes l hl).width) h
  rw [width_sum fun l hl => (bytes l hl).width] at hb
  exact ⟨_,hn,.inr ⟨h,n,rfl,hb,hbits⟩⟩

theorem Choice.small {n : Nat} (h : Choice M fp (.num n)) : n < 2 ^ (8 * fp.length) := by
  rcases h with ⟨l,_,ho,he⟩ | ⟨_,_,he,hb,_⟩
  · rw [← he] at ho; cases ho
  · cases he; exact hb

/-- The two ways in which a first attempt can affect later polls. -/
structure Keeps (P : Prog Th Cta Clu L R) (M N : Mem L) : Prop where
  other : ∀ l, ¬Byte P l → N l = M l
  digits : ∀ l, (N l).2.obj = false → (M l).2.obj = false ∧ M.digit 8 l = N.digit 8 l
  objects : ∀ {t n ls}, (P.env t).bytes (.sp .shared) 8 8 n = some ls →
    ∀ l ∈ ls, (N l).2.obj → ∃ m ∈ ls, (N l).2 = (M m).2

theorem Keeps.refl : Keeps P M M :=
  ⟨fun _ _ => rfl,fun _ h => ⟨h,rfl⟩,fun _ l hl _ => ⟨l,hl,rfl⟩⟩

theorem Keeps.trans (h₁ : Keeps P M N) (h₂ : Keeps P N A) : Keeps P M A := by
  refine ⟨fun l h => (h₂.other l h).trans (h₁.other l h),?_,?_⟩
  · intro l h
    obtain ⟨hn,hp⟩ := h₂.digits l h
    obtain ⟨hm,he⟩ := h₁.digits l hn
    exact ⟨hm,he.trans hp⟩
  · intro t n ls hb l hl ho
    obtain ⟨m,hm,he⟩ := h₂.objects hb l hl ho
    obtain ⟨y,hy,hy'⟩ := h₁.objects hb m hm (he ▸ ho)
    exact ⟨y,hy,he.trans hy'⟩

/-- First-attempt CAS write. Its update defaults to its input on objects. -/
theorem keeps_put {k : Nat}
    (nd : fp.Nodup) (len : fp.length = k) (bytes : ∀ l ∈ fp, Byte P l)
    (inside : ∀ t n ls, (P.env t).mbar (.sp .shared) n = some ls → ∀ l ∈ ls, l ∈ fp → fp ⊆ ls)
    {b x : Nat} {e : Cond} (still : b = x ∨ e.eval (.num b) = some true)
    (hv : Choice M fp v) :
    Keeps P M (M.put fp (((Upd.cas [b, x] k e).eval v).getD v)) := by
  have other (l) (hl : ¬ Byte P l) : l ∉ fp := fun hf => hl (bytes l hf)
  refine ⟨fun l hn => by rw [Mem.put,ite_eq_right (other l hn)],?_,?_⟩
  · intro l hn
    by_cases hl : l ∈ fp
    · rw [Mem.put,ite_eq_left hl] at hn
      rcases hv with ⟨m,hm,ho,rfl⟩ | ⟨no,n,rfl,hb,hbits⟩
      · cases hu : (M m).2 <;> simp [hu,Val.obj,Upd.eval] at ho hn
      rw [retry still (len ▸ hb)]
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      refine ⟨Bool.eq_false_iff.mpr (fun h => no ⟨_,hl,h⟩),?_⟩
      rw [hbits i l hi,Mem.digit_num (n := n) 8 nd (by rw [Mem.put,ite_eq_left hl]) hi]
    · simp only [Mem.digit,Mem.put,ite_eq_right hl] at hn ⊢
      exact ⟨hn,trivial⟩
  · intro t' n ls hq l hl ho
    by_cases hi : l ∈ fp
    · rw [Mem.put,ite_eq_left hi] at ho ⊢
      rcases hv with ⟨m,hm,hmo,rfl⟩ | ⟨_,y,rfl,hb,_⟩
      · refine ⟨m,inside _ _ _ hq l hl hi hm,?_⟩
        cases hu : (M m).2 <;> simp [hu,Val.obj,Upd.eval] at hmo ⊢
      rw [retry still (len ▸ hb)] at ho
      cases ho
    · exact ⟨l,hl,by rw [Mem.put,ite_eq_right hi]⟩

/-- The two sorts of exit tests the front end puts in a loop. -/
def Test (P : Prog Th Cta Clu L R) (fp : List L) (e : Cond) : Prop :=
  (∃ b p rep, e = .exits b p rep) ∨
  (∃ p t n, e = .parity p ∧ (P.env t).bytes (.sp .shared) 8 8 n = some fp)

def Ready (P : Prog Th Cta Clu L R) (M : Mem L) (fp : List L) (e : Cond) : Prop :=
  ∃ v, Mem.Read P.space M fp v ∧ Choice M fp v ∧ e.eval v = some true

omit [DecidableEq L] in
private theorem low {x y : Nat} (hx : x < 2 ^ (8 * fp.length)) (hy : y < 2 ^ (8 * fp.length))
    (same : ∀ i l, fp[i]? = some l → bits x (8 * i) 8 = bits y (8 * i) 8) : x = y := by
  rw [pow_mul] at hx hy
  apply Real.eq_of_bytes hx hy
  intro i hi
  have cut (v : Nat) : v / 256 ^ i % 256 = bits v (8 * i) 8 := by simp only [bits,pow_mul,Nat.reducePow]
  rw [cut x,cut y,same i _ (List.getElem?_eq_getElem hi)]

/-- A pending meeting changes no poll byte. -/
def Published (P : Prog Th Cta Clu L R) (M F : Mem L) : Prop :=
  ∀ l, Byte P l → F l = M l

theorem Keeps.back {F : Mem L} (h : Keeps P M N) (post : Published P N F)
    (bytes : ∀ l ∈ fp, Byte P l)
    {e : Cond} (test : Test P fp e) (r : Ready P F fp e) : Ready P M fp e := by
  obtain ⟨v,_,hv,yes⟩ := r
  rcases test with ⟨b,p,rep,rfl⟩ | ⟨p,t,n,rfl,hb⟩
  · rcases hv with ⟨l,_,ho,rfl⟩ | ⟨no,y,rfl,hb,hy⟩
    · cases he : (F l).2 <;> simp [he,Val.obj,Cond.eval] at ho yes
    have plain (l) (hl : l ∈ fp) : (M l).2.obj = false ∧ M.digit 8 l = F.digit 8 l := by
      have eq := post l (bytes l hl)
      have hn := Bool.eq_false_iff.mpr fun ho => no ⟨l,hl,ho⟩
      rw [eq] at hn
      simpa only [Mem.digit,eq] using h.digits l hn
    have none : ¬∃ l ∈ fp, (M l).2.obj := by
      rintro ⟨l,hl,ho⟩
      rw [(plain l hl).1] at ho
      cases ho
    obtain ⟨x,hc,hx,hbits⟩ := Mem.pick_small (fun l hl => (bytes l hl).width) none
    rw [width_sum fun l hl => (bytes l hl).width] at hc
    have he := low (fp := fp) (x := x) (y := y) hc hb (fun i l hi =>
      (hbits i l hi).symm.trans ((plain l (List.mem_of_getElem? hi)).2.trans (hy i l hi)))
    exact ⟨_,hx,.inr ⟨none,x,rfl,hc,hbits⟩,he ▸ yes⟩
  · rcases hv with ⟨l,hl,ho,rfl⟩ | ⟨_,_,rfl,_⟩
    · have eq := post l (bytes l hl)
      rw [eq] at ho yes
      obtain ⟨m,hm,he⟩ := h.objects hb l hl ho
      have hm' : (M m).2.obj := he ▸ ho
      exact ⟨_,Mem.read_obj hm hm',.inl ⟨m,hm,hm',rfl⟩,he ▸ yes⟩
    · cases yes

end Poll

/-! ## Returning or making the first attempt

A poll can take both stages immediately on an answering value. If
there is none, it can still issue the first access at the current
point in a batch. The blocked access consults the memory at the end
of the batch. -/

variable {Th Cta Clu L R : Type} [DecidableEq L] [DecidableEq R]
  {P : Prog Th Cta Clu L R}

def PollAt (env : Env R L) (s : TState R) : Prop :=
  ∃ g i, env.code[s.pc]? = some (g,i) ∧ g.eval env s = some true ∧
    i.mask = none ∧ independent i = false ∧ ∃ r z, Valid env s r z

structure Polled (P : Prog Th Cta Clu L R) (env : Env R L) (s : TState R) (r : StepOut L) (z : TState R) : Prop where
  valid : Valid env s r z
  meets : z.meets = s.meets
  clu : z.clu = s.clu
  units : r.unit = []
  own : ∀ x ∈ r.own.flatten, ∃ a, x = .acc a ∧ ∀ l ∈ a.fp, Byte P l

namespace Poll

variable {M N : Mem L} {env : Env R L} {s : TState R} {fp : List L} {e : Cond}

/-- The initial memory decides which polls can return. First attempts
are scanned from the evolving memory, and stalls checked on the final one. -/
def Action (P : Prog Th Cta Clu L R) (env : Env R L) (s : TState R) (M N : Mem L) : Prop :=
  (∃ r z, Polled P env s r z ∧ Serial P.space M r) ∨
  ∃ r z, Polled P env s r z ∧
    let es := beforeStage r 1
    let O := es.foldl Effect.advance N
    Scan P.space N es ∧ Keeps P N O ∧
      ∀ F, Keeps P M F → ∀ Z, Published P F Z → Stalled P.space Z r 1

omit [DecidableEq R] in
private theorem stuck (bytes : ∀ l ∈ fp, Byte P l)
    (test : Test P fp e) (no : ¬ Ready P M fp e)
    (pres : Keeps P M N) {F} (post : Published P N F) :
    ∃ v, Mem.Read P.space F fp v ∧ (e.eval v == some true) = false := by
  obtain ⟨v,hv,h⟩ := pick bytes
  exact ⟨v,hv,Bool.eq_false_iff.mpr (fun yes => no (pres.back post bytes test
    ⟨_,hv,h,beq_iff_eq.mp yes⟩))⟩

omit [DecidableEq L] [DecidableEq R] in
private theorem read_ok {a : Access L Empty .thread} {v}
    (rv : a.op.rv? = some v) (h : Mem.Read P.space M a.fp v) (w : a.op.blocks → a.op.answers) :
    (effect Empty.elim a).Ok P.space M :=
  ⟨fun _ he => Option.some.inj (rv.symm.trans he) ▸ h,w⟩

theorem reads {a b : Strength Rd} {use : Use .thread}
     (ne : fp ≠ []) (bytes : ∀ l ∈ fp, Byte P l)
    (test : Test P fp e) (plain : ∀ v, (Op.read (R := Empty) a use v).blocks = false)
    (leaves : ∀ v, Choice M fp v → e.eval v = some true → ∃ z, Polled P env s
      ⟨[[.acc ⟨fp,.read a use v⟩],[.acc ⟨fp,.read b (.wait e) v⟩]],[]⟩ z)
    (stays : ∀ v, ∃ w z, Polled P env s
      ⟨[[.acc ⟨fp,.read a use v⟩],[.acc ⟨fp,.read b (.wait e) w⟩]],[]⟩ z) :
    Action P env s M N := by
  by_cases yes : Ready P M fp e
  · obtain ⟨v,hv,hc,hy⟩ := yes
    obtain ⟨z,hz⟩ := leaves v hc hy
    left
    refine ⟨_,_,hz,?_⟩
    change (effect Empty.elim (p := .thread) ⟨fp,.read a use v⟩).Ok P.space M ∧
      (effect Empty.elim (p := .thread) ⟨fp,.read b (.wait e) v⟩).Ok P.space M ∧ True
    exact ⟨read_ok rfl hv (by rw [plain]; simp), read_ok rfl hv (fun _ => beq_iff_eq.mpr hy),trivial⟩
  obtain ⟨v,hv,_⟩ := pick bytes
  obtain ⟨_,z,hz⟩ := stays v
  right
  refine ⟨_,_,hz,?_,Keeps.refl,?_⟩
  · change (effect Empty.elim (p := .thread) ⟨fp,.read a use v⟩).Ok P.space N ∧ True
    exact ⟨read_ok rfl hv (by rw [plain]; simp),trivial⟩
  · intro F keep Z post
    obtain ⟨x,hx,no⟩ := stuck bytes test yes keep post
    exact ⟨[[.acc ⟨fp,.read a use v⟩]],_,rfl,rfl,.test (.inl (by simp [Clean])) (by simp [Clean])
      rfl ne hx no⟩

theorem cas {sem : Strength (Rd × Wr)} {b x k p : Nat} {body : LoopBody Nat} {rep : Bool}
    (nd : fp.Nodup) (len : fp.length = k) (bytes : ∀ l ∈ fp, Byte P l)
    (inside : ∀ t n ls, (P.env t).mbar (.sp .shared) n = some ls → ∀ l ∈ ls, l ∈ fp → fp ⊆ ls)
    (hk : 0 < k)
    (still : b = x ∨ (Cond.exits body p rep).eval (.num b) = some true)
    (leaves : ∀ v, Choice M fp v → (Cond.exits body p rep).eval v = some true → ∃ z, Polled P env s
      ⟨[[.acc ⟨fp,.rmw sem (.cas [b, x] k (.exits body p rep)) (some .ret) v⟩],
        [.acc ⟨fp,.rmw sem (.atom .cas [b, x] k) (some (.wait (.exits body p rep))) v⟩]],[]⟩ z)
    (stays : ∀ v, ∃ w z, Polled P env s
      ⟨[[.acc ⟨fp,.rmw sem (.cas [b, x] k (.exits body p rep)) (some .ret) v⟩],
        [.acc ⟨fp,.rmw sem (.atom .cas [b, x] k) (some (.wait (.exits body p rep))) w⟩]],[]⟩ z) :
    Action P env s M N := by
  let cond := Cond.exits body p rep
  let first (v) : Access L Empty .thread := ⟨fp,.rmw sem (.cas [b, x] k cond) (some .ret) v⟩
  let last (v) : Access L Empty .thread := ⟨fp,.rmw sem (.atom .cas [b, x] k) (some (.wait cond)) v⟩
  have ne : fp ≠ [] := by intro he; simp [he] at len; omega
  have test : Test P fp cond := .inl ⟨body,p,rep,rfl⟩
  by_cases yes : Ready P M fp cond
  · obtain ⟨v,hv,hc,hy⟩ := yes
    obtain ⟨y,rfl⟩ : ∃ y, v = .num y := by cases v <;> simp [cond,Cond.eval] at hy ⊢
    have small : y < 2 ^ (8 * k) := len ▸ hc.small
    obtain ⟨z,hz⟩ := leaves _ hc hy
    left
    refine ⟨_,_,hz,?_⟩
    change (effect Empty.elim (first (.num y))).Ok P.space M ∧
      (effect Empty.elim (last (.num y))).Ok P.space
        (M.put fp (((Upd.cas [b, x] k cond).eval (.num y)).getD (.num y))) ∧ True
    rw [retry (e := cond) still small]
    have hbnd : y < 2 ^ (fp.map fun l => (P.space l).bits).sum := by
      rwa [width_sum (fun l hl => (bytes l hl).width), len]
    have hr : Mem.Read P.space (M.put fp (.num y)) fp (.num y) :=
      Mem.read_num nd hbnd (fun _ h => by rw [Mem.put,ite_eq_left h])
    exact ⟨read_ok rfl hv (by intro h; cases h),read_ok rfl hr (fun _ => beq_iff_eq.mpr hy),trivial⟩
  obtain ⟨v,hv,hc⟩ := pick bytes
  obtain ⟨_,z,hz⟩ := stays v
  right
  refine ⟨_,_,hz,?_,keeps_put nd len bytes inside still hc,?_⟩
  · change (effect Empty.elim (first v)).Ok P.space N ∧ True
    exact ⟨read_ok rfl hv (by intro h; cases h),trivial⟩
  · intro F keep Z post
    obtain ⟨y,hy,no⟩ := stuck bytes test yes keep post
    exact ⟨[[.acc (first v)]],_,rfl,rfl,.test (.inl (by simp [Clean,first]))
      (by simp [Clean]) rfl ne hy no⟩

end Poll

end Lachesis.Exist
