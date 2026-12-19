import Proofs.Exist.Stalls
import Proofs.Exist.Resources
import Proofs.Exist.Serial

/-!
# Poll attempts and memory

During a batch of failed first attempts, a CAS can replace bytes by
an object from another byte of its footprint. A numeric comparison
can still answer only if all its bytes were numbers or leftovers to
begin with, and then the tested bits have not changed. An answering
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
    ∃ n, v = .num n ∧ ∀ i l, fp[i]? = some l → M.digit 8 l = bits n (8 * i) 8

theorem pick (bytes : ∀ l ∈ fp, Byte P l) :
    ∃ v, Mem.Read P.space M fp v ∧ Choice M fp v := by
  by_cases h : ∃ l ∈ fp, (M l).2.obj
  · obtain ⟨l,hl,ho⟩ := h
    exact ⟨_,Mem.read_obj hl ho,.inl ⟨l,hl,ho,rfl⟩⟩
  obtain ⟨n,hn,hbits⟩ := Mem.pick_num (fun l hl => (bytes l hl).width) h
  exact ⟨_,hn,.inr ⟨h,n,rfl,hbits⟩⟩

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
    Keeps P M (M.put fp (((Upd.cas b x k e).eval v).getD v)) := by
  have other (l) (hl : ¬ Byte P l) : l ∉ fp := fun hf => hl (bytes l hf)
  refine ⟨fun l hn => by rw [Mem.put,ite_eq_right (other l hn)],?_,?_⟩
  · intro l hn
    by_cases hl : l ∈ fp
    · rw [Mem.put,ite_eq_left hl] at hn
      rcases hv with ⟨m,hm,ho,rfl⟩ | ⟨no,n,rfl,hbits⟩
      · cases hu : (M m).2 <;> simp [hu,Val.obj,Upd.eval] at ho hn
      rw [retry still,Option.getD_some]
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      refine ⟨Bool.eq_false_iff.mpr (fun h => no ⟨_,hl,h⟩),?_⟩
      rw [hbits i l hi,Mem.digit_num (n := n % 2 ^ (8 * k)) 8 nd (by rw [Mem.put,ite_eq_left hl]) hi]
      exact (bits_mod n (8 * k) (8 * i) 8 (by omega)).symm
    · simp only [Mem.digit,Mem.put,ite_eq_right hl] at hn ⊢
      exact ⟨hn,trivial⟩
  · intro t' n ls hq l hl ho
    by_cases hi : l ∈ fp
    · rw [Mem.put,ite_eq_left hi] at ho ⊢
      rcases hv with ⟨m,hm,hmo,rfl⟩ | ⟨_,y,rfl,_⟩
      · refine ⟨m,inside _ _ _ hq l hl hi hm,?_⟩
        cases hu : (M m).2 <;> simp [hu,Val.obj,Upd.eval] at hmo ⊢
      rw [retry still,Option.getD_some] at ho
      cases ho
    · exact ⟨l,hl,by rw [Mem.put,ite_eq_right hi]⟩

/-- The two sorts of exit tests the front end puts in a loop. -/
def Test (P : Prog Th Cta Clu L R) (fp : List L) (e : Cond) : Prop :=
  (∃ c sg n rep, e = .cmp c (8 * fp.length) sg n rep) ∨
  (∃ p t n, e = .parity p ∧ (P.env t).bytes (.sp .shared) 8 8 n = some fp)

def Ready (P : Prog Th Cta Clu L R) (M : Mem L) (fp : List L) (e : Cond) : Prop :=
  ∃ v, Mem.Read P.space M fp v ∧ Choice M fp v ∧ e.eval v = some true

omit [DecidableEq L] in
private theorem low {x y : Nat} (same : ∀ i l, fp[i]? = some l →
    bits x (8 * i) 8 = bits y (8 * i) 8) :
    x % 2 ^ (8 * fp.length) = y % 2 ^ (8 * fp.length) := by
  have bd (v : Nat) : v % 2 ^ (8 * fp.length) < 256 ^ fp.length := by
    rw [pow_mul]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  apply Real.eq_of_bytes (bd x) (bd y)
  intro i hi
  have cut (v : Nat) : v % 2 ^ (8 * fp.length) / 256 ^ i % 256 = bits v (8 * i) 8 := by
    simpa only [bits,pow_mul,Nat.reducePow] using bits_mod v (8 * fp.length) (8 * i) 8 (by omega)
  rw [cut x,cut y,same i _ (List.getElem?_eq_getElem hi)]

/-- A pending meeting changes no poll byte. -/
def Published (P : Prog Th Cta Clu L R) (M F : Mem L) : Prop :=
  ∀ l, Byte P l → F l = M l

theorem Keeps.back {F : Mem L} (h : Keeps P M N) (post : Published P N F)
    (bytes : ∀ l ∈ fp, Byte P l)
    {e : Cond} (test : Test P fp e) (r : Ready P F fp e) : Ready P M fp e := by
  obtain ⟨v,_,hv,yes⟩ := r
  rcases test with ⟨c,sg,n,rep,rfl⟩ | ⟨p,t,n,rfl,hb⟩
  · rcases hv with ⟨l,_,ho,rfl⟩ | ⟨no,y,rfl,hy⟩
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
    obtain ⟨x,hx,hbits⟩ := Mem.pick_num (fun l hl => (bytes l hl).width) none
    have he := low (fp := fp) (x := x) (y := y) (fun i l hi =>
      (hbits i l hi).symm.trans ((plain l (List.mem_of_getElem? hi)).2.trans (hy i l hi)))
    exact ⟨_,hx,.inr ⟨none,x,rfl,hbits⟩,by simpa only [Cond.eval,Cmp.on,toInt,he] using yes⟩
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
    (make : ∀ u w, ∃ z, Polled P env s
      ⟨[[.acc ⟨fp,.read a use u⟩],[.acc ⟨fp,.read b (.wait e) w⟩]],[]⟩ z) :
    Action P env s M N := by
  by_cases yes : Ready P M fp e
  · obtain ⟨v,hv,_,hy⟩ := yes
    obtain ⟨z,hz⟩ := make v v
    left
    refine ⟨_,_,hz,?_⟩
    change (effect Empty.elim (p := .thread) ⟨fp,.read a use v⟩).Ok P.space M ∧
      (effect Empty.elim (p := .thread) ⟨fp,.read b (.wait e) v⟩).Ok P.space M ∧ True
    exact ⟨read_ok rfl hv (by rw [plain]; simp), read_ok rfl hv (fun _ => beq_iff_eq.mpr hy),trivial⟩
  obtain ⟨v,hv,_⟩ := pick bytes
  obtain ⟨z,hz⟩ := make v v
  right
  refine ⟨_,_,hz,?_,Keeps.refl,?_⟩
  · change (effect Empty.elim (p := .thread) ⟨fp,.read a use v⟩).Ok P.space N ∧ True
    exact ⟨read_ok rfl hv (by rw [plain]; simp),trivial⟩
  · intro F keep Z post
    obtain ⟨x,hx,no⟩ := stuck bytes test yes keep post
    exact ⟨[[.acc ⟨fp,.read a use v⟩]],_,rfl,rfl,.test (.inl (by simp [Clean])) (by simp [Clean])
      rfl ne hx no⟩

theorem cas {sem : Strength (Rd × Wr)} {b x k n : Nat} {t : Cmp} {sg rep : Bool}
    (nd : fp.Nodup) (len : fp.length = k) (bytes : ∀ l ∈ fp, Byte P l)
    (inside : ∀ t n ls, (P.env t).mbar (.sp .shared) n = some ls → ∀ l ∈ ls, l ∈ fp → fp ⊆ ls)
    (hk : 0 < k)
    (still : b = x ∨ (Cond.cmp t (8*k) sg n rep).eval (.num b) = some true)
    (make : ∀ v y, ∃ z, Polled P env s
      ⟨[[.acc ⟨fp,.rmw sem (.cas b x k (.cmp t (8*k) sg n rep)) (some .ret) v⟩],
        [.acc ⟨fp,.rmw sem (.atom (.cas b x) k) (some (.wait (.cmp t (8*k) sg n rep))) y⟩]],[]⟩ z) :
    Action P env s M N := by
  let cond := Cond.cmp t (8*k) sg n rep
  let first (v) : Access L Empty .thread := ⟨fp,.rmw sem (.cas b x k cond) (some .ret) v⟩
  let last (v) : Access L Empty .thread := ⟨fp,.rmw sem (.atom (.cas b x) k) (some (.wait cond)) v⟩
  have ne : fp ≠ [] := by intro he; simp [he] at len; omega
  have test : Test P fp cond := .inl ⟨t,sg,n,rep,by rw [len]⟩
  by_cases yes : Ready P M fp cond
  · obtain ⟨v,hv,_,hy⟩ := yes
    obtain ⟨y,rfl⟩ : ∃ y, v = .num y := by cases v <;> simp [cond,Cond.eval] at hy ⊢
    let q := y % 2 ^ (8*k)
    obtain ⟨z,hz⟩ := make (.num y) (.num q)
    left
    refine ⟨_,_,hz,?_⟩
    change (effect Empty.elim (first (.num y))).Ok P.space M ∧
      (effect Empty.elim (last (.num q))).Ok P.space
        (M.put fp (((Upd.cas b x k cond).eval (.num y)).getD (.num y))) ∧ True
    have upd := retry (x := y) (k := k) still
    change (Upd.cas b x k cond).eval (.num y) = some (.num q) at upd
    rw [upd,Option.getD_some]
    have hbnd : q < 2 ^ (fp.map fun l => (P.space l).bits).sum := by
      rw [width_sum (fun l hl => (bytes l hl).width), len]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hr : Mem.Read P.space (M.put fp (.num q)) fp (.num q) :=
      Mem.read_num nd hbnd (fun _ h => by rw [Mem.put,ite_eq_left h])
    refine ⟨read_ok rfl hv (by intro h; cases h),read_ok rfl hr (fun _ => ?_),trivial⟩
    change (cond.eval (.num q) == some true) = true
    apply beq_iff_eq.mpr
    simpa only [cond,q,Cond.eval,Cmp.on,toInt,Nat.mod_mod] using hy
  obtain ⟨v,hv,hc⟩ := pick bytes
  obtain ⟨z,hz⟩ := make v v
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
