import Proofs.Snapshot.Fp8Cast.Acts
import Proofs.Snapshot.Fp8Cast.Pipeline.Unit
import Proofs.Snapshot.Fp8Cast.Pipeline.Present

/-! # The kernel's accesses

`seen`: what each access of an execution is: its thread, line, stage and element, its bytes as addresses, and the number
it carries. -/

namespace Lachesis.Cast
open Front Flow Pipeline

/-- `k` bytes of block `u`'s shared memory from address `a`, and of global memory. -/
noncomputable def shs (u a k : Nat) : List Loc := (List.range k).map fun j => sh u (a+j)
def gls (ℓ : KLaunch) (a k : Nat) : List Loc := (List.range k).map fun j => gl ℓ (a+j)

theorem mem_shs {u v a b k : Nat} (ha : 1024 ≤ a ∧ a + k ≤ 25648) (hb : 1024 ≤ b ∧ b < 25648) :
    sh v b ∈ shs u a k ↔ v = u ∧ a ≤ b ∧ b < a + k := by
  simp only [shs,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,eq⟩
    obtain ⟨rfl,rfl⟩ := sh_inj (by omega) hb eq
    exact ⟨rfl,by omega,by omega⟩
  · rintro ⟨rfl,lo,hi⟩
    exact ⟨b-a,by omega,by rw [Nat.add_sub_cancel' lo]⟩

abbrev ld (fp : List Loc) (v : Val) : Ev Loc := .acc ⟨fp,.read .weak .ret v⟩
abbrev st (fp : List Loc) (n : Nat) : Ev Loc := .acc ⟨fp,.write .weak n⟩

/-- Stage `q`'s mbarrier in block `u`. -/
noncomputable abbrev gate (u q : Nat) : List Loc := shs u (25600 + 8*q) 8
def parties : MbCount := ⟨128,by decide⟩

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)

/-- Where stage `q`'s element `i` of a thread lies in `in_sh` and in `out_sh`. -/
def inAt (τ q i : Nat) : Nat := 1024 + 2*τ + (8192*(q%2) + 256*i)
def outAt (τ q i : Nat) : Nat := 17408 + τ + (4096*(q%2) + 128*i)

/-- Where a thread arrives for stage `q`. -/
def payLine (τ q : Nat) : Nat := if τ = 0 then fillLine q + 1 else joinLine q

/-- An access of the kernel. -/
inductive Seen (e : E) : Prop
  | arg {t i fp v} : i < 6 → ((ℓ.prog program).env t).bytes (.sp .param) 8 8 (slot i) = some fp → S.Own G name t i 0 (ld fp v) e → Seen e
  | flag {t v} : noop ℓ ≠ 0 → S.Own G name t 9 0 (ld (gls ℓ (noop ℓ) 4) v) e → Loaded 4 v (S.ρ t 9) → Seen e
  | factor {t v} : scale ℓ ≠ 0 → S.Own G name t 18 0 (ld (gls ℓ (scale ℓ) 4) v) e → Loaded 4 v (S.ρ t 18) → Seen e
  /-- Thread 0 makes stage `q`'s mbarrier, and ends it. -/
  | make {t q} : t.2.val = 0 → q < 4 → S.Own G name t (24+2*q) 0 (.acc ⟨gate t.1 q,.fresh parties⟩) e → Seen e
  | drop {t q v} : t.2.val = 0 → q < 4 → S.Own G name t (1106+2*q) 0 (.acc ⟨gate t.1 q,.rmw .weak .inval none v⟩) e → Seen e
  | pay {t q v} : q < 4 → S.Own G name t (payLine t.2 q) 0 (.acc ⟨gate t.1 q,.rmw (.strong (.relaxed,.release) .cta)
      (.mb 1 (if t.2.val = 0 then 8192 else 0)) (some .ret) v⟩) e → Seen e
  | test {t q v} : q < 4 → S.Own G name t (awaitLine q) 0 (.acc ⟨gate t.1 q,.read (.strong .relaxed .cta) (.test (.parity false)) v⟩) e → Seen e
  | await {t q v} : q < 4 → S.Own G name t (awaitLine q) 1 (.acc ⟨gate t.1 q,.read (.strong .acquire .cta) (.wait (.parity false)) v⟩) e → Seen e
  /-- The copy in. -/
  | fill {t q f} : t.2.val = 0 → q < 4 → S.Own G name t (fillLine q) 0 (.issue .bulkMb) f →
      Filling G f 8192 (gls ℓ (input ℓ + 32768*t.1 + 8192*q) 8192) (shs t.1 (1024 + 8192*(q%2)) 8192) (gate t.1 q) e → Seen e
  | fetch {t q i v} : q < 4 → i < 32 → S.Own G name t (fetch q i) 0 (ld (shs t.1 (inAt t.2 q i) 2) v) e → Loaded 2 v (S.ρ t (fetch q i)) → Seen e
  | keep {t q i} : q < 4 → i < 32 → S.Own G name t (keep q i) 0 (st (shs t.1 (outAt t.2 q i) 1) (S.ρ t (round q i) % 2^8)) e → Seen e
  /-- The copy out. -/
  | ship {t q f} : t.2.val = 0 → q < 4 → S.Own G name t (shipLine q) 0 (.issue .bulkGroup) f →
      Draining G f (shs t.1 (17408 + 4096*(q%2)) 4096) (gls ℓ (output ℓ + 16384*t.1 + 4096*q) 4096) e → Seen e
  | save {t} : amax ℓ ≠ 0 → t.2.val % 32 = 0 → S.Own G name t 1073 0 (st (shs t.1 (25632 + 4*(t.2/32)) 4) (S.ρ t 1066 % 2^32)) e → Seen e
  | peek {t v} : amax ℓ ≠ 0 → t.2.val ≤ 3 → S.Own G name t 1084 0 (ld (shs t.1 (25632 + 4*t.2) 4) v) e → Loaded 4 v (S.ρ t 1084) → Seen e
  | raise {t v} : t.2.val = 0 → amax ℓ ≠ 0 → S.Own G name t 1093 0 (.acc ⟨gls ℓ (amax ℓ) 4,.rmw (.strong (.relaxed,.relaxed) .gpu)
      (.atom (.alu (.max 32 true)) [S.ρ t 1088 % 2^32] 4) (some .ret) v⟩) e → Seen e
  | publish {t} : t.2.val = 0 → t.1.val = 0 → S.Own G name t 1102 0 (st (gls ℓ (scaleInv ℓ) 4) (S.ρ t 1100 % 2^32)) e → Seen e

variable {S G name}

theorem one_event {α : Type} {x y : α} {k j : Nat} (h : (([[x]] : List (List α))[k]?).bind (·[j]?) = some y) : k = 0 ∧ x = y := by
  match k, j with
  | 0, 0 => exact ⟨rfl,by simpa using h⟩
  | 0, _+1 | _+1, _ => simp at h

/-- **Each access of an execution** is at a word where threads meet, or one of the kernel's. -/
theorem seen {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}
    (go : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop ≠ .skip → ¬Skipped ℓ program) (P : Part program runs G name) {e : E}
    (real : ¬G.IsInit e) (some_ : G.fp e ≠ [] ∨ G.IsMemOp e) :
    (∃ l, G.fp e = [l] ∧ ((∃ c w m, l = .meet c w m) ∨ ∃ c, l = .bar c 0)) ∨ Seen (story h inputs tape) G name e := by
  set S := story h inputs tape with hS
  have row_is {t i p a r} (row : S.Row t i p a r) : Is (kindOf ℓ t (value (tape t) 9)) p a := sort (kind_mem _ _ _) row.act
  have args (t) := value_args h inputs (tape t)
  have fl {v a : Nat} {s : Thread ℓ} (hv : v < 6) (e : given ℓ s v = a) (lt : a < 2^64) :
      (Term.disp (.var v) 64 0).eval (value (tape s)) = a := by
    rw [float_eval _ v (by rw [args s v hv,e]; exact lt),args s v hv,e]
  have mb {t : Thread ℓ} {q : Nat} {fp : List Loc} (hq : q < 4)
      (hb : ((ℓ.prog program).env t).mbar (.sp .shared) (25600 + 8*q) = some fp) : fp = gate t.1 q :=
    h.bytes_shared hb (by omega)
  cases he : G.ev e with
  | init l v => exact (real ⟨l,v,he⟩).elim
  | unit f b =>
    right
    obtain ⟨t,p,i,r,j,hn,⟨dst,src,n,mb',ls,ld,lm,row,own,h1,h2,h3,shape⟩|⟨dst,src,n,ls,ld,row,own,h1,h2,shape⟩⟩ := S.unit_shape P he
    · have is := row_is row
      cases is with
      | @fill q skip lead hq =>
        have cast := go t skip
        rw [show (Term.lit 8192).eval (S.ρ t) % 2^32 = 8192 from rfl] at *
        have e1 := (Host.bytes_global h1).1
        have e2 := h.bytes_shared h2 (by change 1024 + 8192*(q%2) + 8192 ≤ _; omega)
        have e3 := mb hq h3
        rw [show Term.eval (S.ρ t) (past SRC (8192*q)) = _ from src_eval h (tape t) cast (by omega)] at e1
        rw [e1,e2,e3] at shape
        exact .fill (by simpa [kindOf] using lead) hq own shape
    · have is := row_is row
      cases is with
      | @ship q skip lead hq =>
        rw [show (Term.lit 4096).eval (S.ρ t) % 2^32 = 4096 from rfl] at *
        have e1 := h.bytes_shared h1 (by change 17408 + 4096*(q%2) + 4096 ≤ _; omega)
        have e2 := (Host.bytes_global h2).1
        rw [show Term.eval (S.ρ t) (past DST (4096*q)) = _ from dst_eval h (tape t) (by omega)] at e2
        rw [e1,e2] at shape
        exact .ship (by simpa [kindOf] using lead) hq own shape
  | own t s k x =>
    rcases S.own_cases P he with ⟨m,hm⟩|⟨i,j,p,a,r,rfl,row,hn,hx⟩
    · exact .inl ⟨_,by rw [Exec.fp,he]; exact hm,.inl ⟨_,_,_,rfl⟩⟩
    have own : S.Own G name t p k x e := row.own P hx hn
    have is := row_is row
    have shape := row.record
    have none_ (h : x.fp = []) (no : (x matches .acc _) = false) : False := by
      rcases some_ with some_|mem
      · exact some_ (by rw [Exec.fp,he]; exact h)
      · cases x <;> first | (simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,he] at mem; done) | cases no
    have lead {b : Bool} (hb : (kindOf ℓ t (value (tape t) 9)).lead = b) : (t.2.val == 0) = b := hb
    cases is <;> simp only [Act.map,Act.Record] at shape
    case arg hi =>
      obtain ⟨fp,v,hb,-,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      exact .inr (.arg hi hb own)
    case flag pass =>
      obtain ⟨fp,v,hb,hv,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      have e1 := (Host.bytes_global hb).1
      rw [show Term.eval (S.ρ t) _ = _ from fl (v := 5) (s := t) (by decide) rfl (arg_lt h 6)] at e1
      subst e1
      exact .inr (.flag (fun h0 => pass (by simp [kindOf,h0])) own hv)
    case factor hs skip =>
      obtain ⟨fp,v,hb,hv,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      have e1 := (Host.bytes_global hb).1
      rw [show Term.eval (S.ρ t) _ = _ from fl (v := 4) (s := t) (by decide) rfl (arg_lt h 4)] at e1
      subst e1
      exact .inr (.factor (by simpa [kindOf] using hs) own hv)
    case make q _ hl hq =>
      obtain ⟨fp,c,hb,hc,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      obtain rfl := mb hq hb
      obtain rfl : c = parties := by cases hc; rfl
      exact .inr (.make (by simpa using lead hl) hq own)
    case drop q _ hl hq =>
      obtain ⟨fp,v,hb,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      obtain rfl := mb hq hb
      exact .inr (.drop (by simpa using lead hl) hq own)
    case expect q _ hl hq =>
      obtain ⟨fp,v,hb,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      obtain rfl := mb hq hb
      have l : t.2.val = 0 := by simpa using lead hl
      refine .inr (.pay (t := t) (v := v) hq ?_)
      rw [payLine,ite_eq_left l,ite_eq_left l]
      exact own
    case join q _ hl hq =>
      obtain ⟨fp,v,hb,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      obtain rfl := mb hq hb
      have l : ¬t.2.val = 0 := by simpa using lead hl
      refine .inr (.pay (t := t) (v := v) hq ?_)
      rw [payLine,ite_eq_right l,ite_eq_right l]
      exact own
    case await q _ hq =>
      obtain ⟨fp,v,w,hb,rfl⟩ := shape
      obtain rfl := mb hq hb
      match k, j, hx with
      | 0, 0, hx => cases hx; exact .inr (.test hq own)
      | 1, 0, hx => cases hx; exact .inr (.await hq own)
      | 0, _+1, hx | 1, _+1, hx | _+2, _, hx => simp at hx
    case fetch q i _ hq hi =>
      obtain ⟨fp,v,hb,hv,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      have e1 := in_eval h (tape t) (n := 8192*(q%2) + 256*i) (by omega)
      rw [show Term.eval (S.ρ t) _ = _ from e1] at hb
      obtain rfl := h.bytes_shared hb (by have := h.tid t; omega)
      exact .inr (.fetch hq hi own hv)
    case keep q i _ hq hi =>
      obtain ⟨fp,hb,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      have e1 := out_eval h (tape t) (n := 4096*(q%2) + 128*i) (by omega)
      rw [show Term.eval (S.ρ t) _ = _ from e1] at hb
      obtain rfl := h.bytes_shared hb (by have := h.tid t; omega)
      exact .inr (.keep hq hi own)
    case save _ ha hd =>
      obtain ⟨fp,hb,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      rw [show Term.eval (S.ρ t) _ = _ from save_eval h (tape t)] at hb
      obtain rfl := h.bytes_shared hb (by have := h.tid t; omega)
      exact .inr (.save (by simpa [kindOf] using ha) (by simpa [kindOf] using hd) own)
    case peek _ ha hf =>
      obtain ⟨fp,v,hb,hv,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      have hf : t.2.val ≤ 3 := by simpa [kindOf] using hf
      rw [show Term.eval (S.ρ t) _ = _ from peek_eval h (tape t)] at hb
      obtain rfl := h.bytes_shared hb (by omega)
      exact .inr (.peek (by simpa [kindOf] using ha) hf own hv)
    case raise _ ha hl =>
      obtain ⟨fp,v,hb,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      have e1 := (Host.bytes_global hb).1
      rw [show Term.eval (S.ρ t) _ = _ from fl (v := 2) (s := t) (by decide) rfl (arg_lt h 2)] at e1
      subst e1
      exact .inr (.raise (by simpa using lead hl) (by simpa [kindOf] using ha) own)
    case publish _ hl hh =>
      obtain ⟨fp,hb,rfl⟩ := shape
      obtain ⟨rfl,rfl⟩ := one_event hx
      have e1 := (Host.bytes_global hb).1
      rw [show Term.eval (S.ρ t) _ = _ from fl (v := 3) (s := t) (by decide) rfl (arg_lt h 3)] at e1
      subst e1
      have hh : t.2.val = 0 ∧ t.1.val = 0 := by simpa [kindOf] using hh
      exact .inr (.publish hh.1 hh.2 own)
    case bar =>
      obtain ⟨mt,v,w,rfl⟩ := shape
      left
      suffices ∃ l, x.fp = [l] ∧ ((∃ c w m, l = .meet c w m) ∨ ∃ c, l = .bar c 0) by simpa only [Exec.fp,he] using this
      obtain ⟨us,hu,hx⟩ := Option.bind_eq_some_iff.mp hx
      have mem := List.mem_of_getElem? hu
      have mem' := List.mem_of_getElem? hx
      simp only [syncEvs,barEvs,ite_true,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem'
      · rcases mem' with rfl|rfl <;> exact ⟨_,rfl,.inl ⟨_,_,_,rfl⟩⟩
      · subst mem'; exact ⟨_,rfl,.inl ⟨_,_,_,rfl⟩⟩
      · subst mem'; exact ⟨_,rfl,.inr ⟨_,rfl⟩⟩
      · subst mem'; exact ⟨_,rfl,.inr ⟨_,rfl⟩⟩
    case pass =>
      obtain ⟨mt,rfl,-⟩ := shape
      left
      suffices ∃ l, x.fp = [l] ∧ ((∃ c w m, l = .meet c w m) ∨ ∃ c, l = .bar c 0) by simpa only [Exec.fp,he] using this
      obtain ⟨us,hu,hx⟩ := Option.bind_eq_some_iff.mp hx
      have mem := List.mem_of_getElem? hu
      have mem' := List.mem_of_getElem? hx
      simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem'
      · rcases mem' with rfl|rfl <;> exact ⟨_,rfl,.inl ⟨_,_,_,rfl⟩⟩
      · subst mem'; exact ⟨_,rfl,.inl ⟨_,_,_,rfl⟩⟩
    case sum => obtain ⟨rfl,-⟩ := shape; simp at hx
    case fill => obtain ⟨_,_,_,_,_,-,-,-,rfl⟩ := shape; obtain ⟨-,rfl⟩ := one_event hx; exact (none_ rfl rfl).elim
    case ship => obtain ⟨_,_,_,-,-,rfl⟩ := shape; obtain ⟨-,rfl⟩ := one_event hx; exact (none_ rfl rfl).elim
    all_goals subst shape; obtain ⟨-,rfl⟩ := one_event hx; exact (none_ rfl rfl).elim

end Lachesis.Cast
