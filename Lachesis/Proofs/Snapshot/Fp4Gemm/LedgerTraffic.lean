import Proofs.Snapshot.Fp4Gemm.LedgerRecords
import Proofs.Snapshot.Fp4Gemm.Events

/-! # Every write of an mbarrier's bytes, and every step of an object there

`traffic`: such an event initializes a word in a thread's head, is a payment of the ledger, or is a poll or a wait after the cluster
barrier. `paid` and `waited`: what a payment and a returned wait are, as events. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {p : Spot} {s z : State} {r : StepOut Loc} {i : Instr Nat} {w w' : Word}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

namespace Word
/-- A word's eight bytes. -/
def fp (w : Word) : List Loc := bytes w.home w.off 8

/-- What a seat's payment does to the word. -/
def told (w : Word) (s : Seat) : Upd := .mb ((batchOf w).weight s) ((batchOf w).bytes s)

theorem bounds (real : w.Real ℓ) : w.off % 8 = 0 ∧ w.off + 8 ≤ 104 := by
  cases w <;> have := real <;> simp only [off,full',empty',Real] at this ⊢ <;> first | omega | decide

theorem mem_fp {u o : Nat} : octet u o ∈ w.fp ↔ u = w.home ∧ w.off ≤ o ∧ o < w.off + 8 := octet_mem

theorem word8 (real : w.Real ℓ) : Valid.Word8 w.fp := ⟨_,_,(bounds real).1,(bounds real).2,rfl⟩

/-- Two words of the launch share no byte. -/
theorem apart (real : w.Real ℓ) (real' : w'.Real ℓ) {l : Loc} (a : l ∈ w.fp) (b : l ∈ w'.fp) : w = w' := by
  obtain ⟨j,hj,rfl⟩ := mem_bytes.mp a
  obtain ⟨home,_,_⟩ := octet_mem.mp b
  have := bounds real; have := bounds real'
  have same : w.off = w'.off := by omega
  have e1 : Fp4.accFull = 80 := rfl
  have e2 : Fp4.accEmpty = 88 := rfl
  have e3 : Fp4.paired = 96 := rfl
  cases w <;> cases w' <;> simp only [Word.home,off,full',empty',Real] at home same real real' <;>
    first | (exfalso; omega) | (congr 1 <;> omega)
end Word

/-- A commit to the pair tells the word at one place of both CTAs. -/
theorem Host.commits (h : Host ℓ) {o : Nat} (ho : o + 8 ≤ 228352) (al : o % 8 = 0)
    (run : Took Eₜ s (.commit (.imm (place (rank t) o)) (some (.imm 3))) r z) : ∃ ws : List Val, r = ⟨[([0,1].map fun q => bytes (2 * pair t + q) o 8).map fun _ => .issue .commit],
      (([0,1].map fun q => bytes (2 * pair t + q) o 8).zip ws).map fun p => [.signal p.1 (.mb 1 0) p.2]⟩ := by
  obtain ⟨ws,_,e,_⟩ := Shape.commit (mask := some 3) (h.both (rank_lt t) (by omega))
    (by simp [h.mbar (.pair 0 (by decide)) ho al,h.mbar (.pair 1 (by decide)) ho al]; rfl) run
  exact ⟨ws,e⟩

theorem Ref.fits.apart {q a b k j : Nat} (f : Ref.fits q (.unit a b)) : ¬Ref.fits q (.own k j) := fun g => by
  unfold Ref.fits at f g
  split_ifs at f g

theorem Ref.fits.ship {q k j : Nat} (hq : q ∈ ships) (f : Ref.fits q (.unit k j)) : j = 2 := by
  unfold Ref.fits at f
  rw [ite_eq_right ((by decide : ∀ q ∈ ships, q ∉ [244,757,878]) _ hq),ite_eq_left hq] at f
  exact (Ref.unit.inj f).2

/-- The lines whose own event pays, and those whose units do. -/
theorem Ref.fits.who {q : Nat} {ref : Ref} (f : ref.fits q) (line : q ∈ payLines) : match ref with
    | .own .. => q = 244 ∨ q = 757 ∨ q = 878 | .unit .. => q ∈ [257,266,279,291,301,611,628] := by
  unfold Ref.fits at f
  split_ifs at f with a b
  · subst f; simpa using a
  · subst f; exact List.mem_append_left [611,628] b
  · cases ref with
    | own => simp at f
    | unit => exact (by decide : ∀ q ∈ payLines, q ∉ [244,757,878] → q ∈ [257,266,279,291,301,611,628]) _ line a

/-- **What the record of a paying call does**: at the events it pays by it tells its words, and besides it only issues and moves data. -/
theorem Gives.record (h : Host ℓ) (g : Gives t p i) (run : Took Eₜ s i r z) :
    (∀ k j x, (r.own[k]?).bind (·[j]?) = some x → (k = 0 ∧ j = 0 ∧ ∃ w n s o v, Word.Real ℓ w ∧ s ∈ due w ∧ Pays ℓ w n s t p (.own 0 0) ∧
        x = .acc ⟨w.fp,.rmw o (w.told s) (some .ret) v⟩) ∨ (∃ op, x = .issue op ∧ (p.pc ∈ ships → op = .bulkMb)) ∧ ¬Ref.fits p.pc (.own k j)) ∧
    ∀ k j b, (r.unit[k]?).bind (·[j]?) = some b → (∃ w n s v, Word.Real ℓ w ∧ s ∈ due w ∧ Pays ℓ w n s t p (.unit k j) ∧ b = .signal w.fp (w.told s) v) ∨
      (Valid.moves b.op = true ∧ ((∀ l ∈ b.fp, Valid.Soft l) ∧ b.op.operand? ≠ some .tmem ∧ b.op.operand? ≠ some .acc) ∧
        ∀ s, b.op = .copy s → ∃ b' v, (r.unit[k]?).bind (·[s]?) = some b' ∧ b'.op = .read .weak (.feed .src) v) ∧
        ¬Ref.fits p.pc (.unit k j) := by
  cases g with
  | @arrive w n r' x d s' q sp real due names pay told =>
    have b := Word.bounds real
    obtain ⟨v,n',rfl,_⟩ := Shape.arrive (h.mbar names (by omega) b.1) run
    refine ⟨fun k j a ha => .inl ?_,fun k j b hb => by simp at hb⟩
    rcases k with _ | k <;> rcases j with _ | j <;> simp at ha
    refine ⟨rfl,rfl,w,n,s',q,v,real,due,pay,?_⟩
    have : (x : Int) % 4294967296 = x := by omega
    rw [← ha,Word.told,told.1,told.2.1,this]; rfl
  | @commit o all =>
    obtain ⟨w₀,n₀,s₀,real₀,due₀,_,off₀,pay₀,_⟩ := all 0 (by decide)
    have b := Word.bounds real₀
    obtain ⟨ws,rfl⟩ := h.commits (by omega) (by omega) run
    refine ⟨fun k j a ha => .inr ⟨?_,(pay₀.line due₀).2.1.apart⟩,fun k j b hb => .inl ?_⟩
    · rcases k with _ | k <;> simp at ha
      rcases j with _ | _ | j <;> simp at ha <;> exact ⟨_,ha.symm,fun ship => absurd ((pay₀.line due₀).2.1.ship ship) (by decide)⟩
    · obtain ⟨us,hu,hj⟩ := Option.bind_eq_some_iff.mp hb
      simp only [List.getElem?_map,Option.map_eq_some_iff] at hu
      obtain ⟨⟨fp,v⟩,hz,rfl⟩ := hu
      obtain ⟨hf,_⟩ := List.getElem?_zip_eq_some.mp hz
      obtain ⟨lt,rfl⟩ : k < 2 ∧ fp = bytes (2 * pair t + k) o 8 := by rcases k with _ | _ | k <;> simp at hf <;> exact ⟨by decide,hf.symm⟩
      obtain ⟨w,n,s',real,due,home,off,pay,one,none'⟩ := all k lt
      rcases j with _ | j <;> simp at hj
      refine ⟨w,n,s',v,real,due,pay,?_⟩
      rw [← hj,Word.told,one,none',Word.fp,home,off]
  | @load i' n dst a total m tile _ hi real pay brings into placed box =>
    obtain ⟨ls,ld,lf,v,w,rfl,soft⟩ := h.lands hi into placed box run
    obtain ⟨due,one,all⟩ := brings_due (z := pair t) (g := i') (rank_lt t) brings
    have ship : p.pc ∈ ships := (List.mem_map_of_mem (f := Prod.fst) brings : _ ∈ boxes.map Prod.fst)
    have other {j : Nat} (h : j ≠ 2) : ¬Ref.fits p.pc (.unit 0 j) := fun f => h (f.ship ship)
    refine ⟨fun k j a ha => .inr ⟨?_,(pay.line due).2.1.apart⟩,fun k j b hb => ?_⟩
    · rcases k with _ | k <;> rcases j with _ | j <;> simp [tileRec] at ha
      exact ⟨_,ha.symm,fun _ => rfl⟩
    rcases k with _ | k <;> simp only [tileRec,List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,Option.bind_none,reduceCtorEq] at hb
    rcases j with _ | _ | _ | j <;> simp at hb
    · subst hb; exact .inr ⟨⟨rfl,⟨fun l m => soft l (by simp [m]),nofun,nofun⟩,nofun⟩,other (by decide)⟩
    · subst hb; exact .inr ⟨⟨rfl,⟨fun l m => soft l (by simp [m]),nofun,nofun⟩,fun s e => by cases e; exact ⟨_,_,rfl,rfl⟩⟩,other (by decide)⟩
    · refine .inl ⟨.full (pair t) i',n,(rank t,p.pc),w,⟨real,hi⟩,due,pay,?_⟩
      rw [← hb,Word.told,one,all]; rfl
    · have := List.mem_of_getElem? hb
      simp only [List.mem_ite_nil_left,List.mem_singleton] at this
      obtain ⟨_,rfl⟩ := this
      exact .inr ⟨⟨rfl,⟨fun l m => soft l (by simp [m]),nofun,nofun⟩,nofun⟩,other (by omega)⟩

/-- So every access of a paying call is of the kinds. -/
theorem Gives.kinds (h : Host ℓ) (g : Gives t p i) (line : p.pc ∈ payLines) (run : Took Eₜ s i r z) : Valid.Kinds t p.pc r := by
  obtain ⟨own,unit⟩ := g.record h run
  refine ⟨fun {k j a} hx => ?_,fun us hu => ⟨(by decide : ∀ q ∈ payLines, q ∉ [379,643,645]) _ line,fun a ha => ?_⟩⟩
  · rcases own _ _ _ hx with ⟨rfl,rfl,w,n,s,_,_,real,due,pay,e⟩ | ⟨⟨_,e,_⟩,_⟩ <;> cases e
    exact .pay ((pay.line due).2.1.who line) ⟨rfl,rfl⟩ (Word.word8 real) rfl
  · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hu
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    rcases unit k j a (by rw [hk]; exact hj) with ⟨w,n,s,_,real,due,pay,rfl⟩ | ⟨⟨m,soft,src⟩,_⟩
    · exact ⟨.pay ((pay.line due).2.1.who line) (Word.word8 real) rfl,nofun⟩
    · exact ⟨.moved ⟨m,.inl soft⟩,by simpa only [hk,Option.bind_some] using src⟩

/-- An initialization's record. -/
theorem Host.seeds_record (h : Host ℓ) {o n : Nat} (hs : (p.pc,o,n) ∈ seeds0 ++ seeds5) (run : Took Eₜ s (.mbInit (.imm (place (rank t) o)) (.imm n)) r z) :
    ∃ c : MbCount, c.1 = n ∧ r = ⟨[[.acc ⟨bytes t.1.val o 8,.fresh c⟩]],[]⟩ := by
  have all : ∀ x ∈ seeds0 ++ seeds5, x.2.1 + 8 ≤ 228352 ∧ x.2.1 % 8 = 0 ∧ x.2.2 < 2^32 := by decide
  obtain ⟨a,b,c⟩ := all _ hs
  obtain ⟨c',e,rfl,_⟩ := Shape.fresh (h.mbar .own a b) run
  exact ⟨c',e.trans (Nat.mod_eq_of_lt c),rfl⟩

variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {e : E} {m n u o : Nat} {c : Slot}

/-- Event `e` belongs to the call that thread `t` makes at `c`, its `m`-th place, not past where it stops. -/
structure At (T : Tale v live wins) (e : E) (t : Thread ℓ) (m : Nat) (c : Slot) (r : StepOut Loc) : Prop where
  pos : (v.name e).record = some (t,m)
  le : m ≤ live t
  row : (runs t)[m]? = some r
  slot : (tape t (wins t))[m]? = some c
  op : c.op.isSome
  took : Took ((ℓ.prog program).env t) ((v.run t).st m) (callAt t c.spot (data ((v.run t).st m))) r ((v.run t).st (m+1))

variable (T : Tale v live wins)

theorem At.made {T : Tale v live wins} {r : StepOut Loc} (a : At T e t m c r) : Made t (wins t) c.spot := ⟨c,List.mem_of_getElem? a.slot,a.op,rfl⟩

theorem At.post {T : Tale v live wins} {r : StepOut Loc} (a : At T e t m c r) {n : Nat} {s : Seat} {q : Ref} (real : w.Real ℓ) (hs : s ∈ due w)
    (pay : Pays ℓ w n s t c.spot q) (name : v.name e = q.name t m) : (ledger T).Post w n s e :=
  ⟨hs,real,hs,t,c.spot,q,pay,m,c,a.le,a.slot,a.op,rfl,name⟩

theorem Happens.at_ {q : Ref} (h : Happens v live wins t p q e) : ∃ m c r, At T e t m c r ∧ c.spot = p ∧ v.name e = q.name t m := by
  obtain ⟨m,c,le,hc,op,here,name⟩ := h
  have pos : (v.name e).record = some (t,m) := by rw [name]; cases q <;> rfl
  have row := List.getElem?_eq_getElem (v.index.record pos)
  exact ⟨m,c,_,⟨pos,le,row,hc,op,T.took le row hc op⟩,here,name⟩

/-- **The events at the mbarriers' bytes.** -/
theorem traffic (act : G.Writes e ∨ G.obj e) (real : ¬G.IsInit e) (at_ : G.In e (octet u o)) (ho : Valid.gauge o) :
    ∃ t m c r, At T e t m c r ∧ ((∃ o' n, (c.spot.pc,o',n) ∈ seeds0 ++ seeds5 ∧ G.obj e = false ∧ v.name e = .own t m 0 0 ∧ u = t.1.val ∧ o' ≤ o ∧ o < o' + 8) ∨
      (∃ w n s q, Word.Real ℓ w ∧ s ∈ due w ∧ Pays ℓ w n s t c.spot q ∧ v.name e = q.name t m) ∨
      (¬G.Writes e ∧ 156 < c.spot.pc ∧ ∃ a, a % 8 = 0 ∧ G.fp e = bytes t.1.val a 8)) := by
  obtain ⟨t,m,r,pos,row,kind⟩ := v.index.access act real
  have o1 : o < 104 := ho
  have le : m ≤ live t := by
    rcases T.reach.near e t m pos with le | ⟨_,no⟩
    · exact le
    by_contra! lt
    obtain ⟨o',lo,_,eq⟩ := T.reach.stray e t m _ pos lt (act.resolve_right no) at_
    have := (octet_inj.mp eq).2; omega
  obtain ⟨c,r',row',hc,op,took⟩ := T.placed pos le
  obtain rfl := Option.some.inj (row.symm.trans row')
  have A : At T e t m c r := ⟨pos,le,row,hc,op,took⟩
  refine ⟨t,m,c,r,A,?_⟩
  have clear (no : Clear r (octet u o)) : False := by
    rcases kind with ⟨k,j,a,_,here,ev⟩ | ⟨k,j,b,_,here,fp,wr⟩
    · obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp here
      have hl : octet u o ∈ a.fp := by simpa [Exec.In,Exec.fp,ev,Ev.fp] using at_
      obtain ⟨x,y⟩ := no.own st (List.mem_of_getElem? hs) a (List.mem_of_getElem? ha) hl
      simp [Exec.Writes,Exec.obj,Exec.acc?,ev,x,y] at act
    · obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp here
      rw [Exec.In,fp] at at_
      rw [no.unit us (List.mem_of_getElem? hu) b (List.mem_of_getElem? hb) at_] at wr; cases wr
  by_cases line : c.spot.pc ∈ payLines
  · obtain ⟨own,unit⟩ := (gives T.host A.made line).record T.host took
    refine .inr (.inl ?_)
    rcases kind with ⟨k,j,a,name,here,ev⟩ | ⟨k,j,b,name,here,fp,wr⟩
    · rcases own k j _ here with ⟨rfl,rfl,w,n,s,_,_,real,due,pay,_⟩ | ⟨⟨_,bad,_⟩,_⟩
      · exact ⟨w,n,s,_,real,due,pay,name⟩
      · cases bad
    · rcases unit k j b here with ⟨w,n,s,_,real,due,pay,_⟩ | ⟨far,_⟩
      · exact ⟨w,n,s,_,real,due,pay,name⟩
      · exact ((show ¬Valid.gauge o from far.2.1.1 (octet u o) (by rwa [Exec.In,fp] at at_)) ho).elim
  have L := leaves (ℓ := ℓ) (t := t) (x := data ((v.run t).st m)) line
  generalize callAt t c.spot (data ((v.run t).st m)) = i at took L
  cases L with
  | idle quiet => exact (clear (T.host.idles quiet took)).elim
  | keep hs hj four => exact (clear (T.host.keeps_clear hs hj four (by omega) took)).elim
  | alloc => exact (clear (T.host.alloc_clear (by unfold Valid.gauge at ho; omega) took)).elim
  | wait late fits =>
    obtain ⟨x,y,rfl,_⟩ := Shape.wait (T.host.mbar .own (by omega) fits.2) took
    rcases kind with ⟨k,j,a,_,here,ev⟩ | ⟨k,j,b,_,here,_⟩
    · refine .inr (.inr ⟨?_,late,_,fits.2,?_⟩) <;> rcases k with _ | _ | k <;> rcases j with _ | j <;> simp at here <;> subst here
      · simp [Exec.Writes,Exec.acc?,ev]; rfl
      · simp [Exec.Writes,Exec.acc?,ev]; rfl
      · rw [Exec.fp,ev]; rfl
      · rw [Exec.fp,ev]; rfl
    · simp at here
  | @init o' n seed =>
    obtain ⟨c',_,rfl⟩ := T.host.seeds_record seed took
    left
    rcases kind with ⟨k,j,a,name,here,ev⟩ | ⟨k,j,b,name,here,fp,wr⟩
    · rcases k with _ | k <;> rcases j with _ | j <;> simp at here
      subst here
      have : octet u o ∈ bytes t.1.val o' 8 := by simpa [Exec.In,Exec.fp,ev,Ev.fp] using at_
      obtain ⟨a,b,d⟩ := octet_mem.mp this
      exact ⟨o',n,seed,by rw [Exec.obj,Exec.acc?,ev]; rfl,name,a,b,d⟩
    · simp at here

/-- **What a payment is**: its seat's update, on its word. -/
theorem paid {w : Word} {n : Nat} {s : Seat} (post : (ledger T).Post w n s e) : G.upd? e = some (w.told s) ∧ G.fp e = w.fp := by
  obtain ⟨_,real,due,t,p,q,pay,hap⟩ := post
  obtain ⟨m,c,r,A,rfl,name⟩ := hap.at_ T
  obtain ⟨line,fits,_⟩ := pay.line due
  obtain ⟨own,unit⟩ := (gives T.host A.made line).record T.host A.took
  have ev := v.index.atName e
  rw [name] at ev
  cases q with
  | own k j =>
    simp only [Ref.name,Prog.evAt,ownAt,A.row,Option.bind_some,Option.map_eq_some_iff] at ev
    obtain ⟨x,here,_⟩ := ev
    have ev := v.index.own name A.row here
    rcases own k j x here with ⟨rfl,rfl,w',n',s',_,_,real',due',pay',rfl⟩ | ⟨_,no⟩
    · obtain ⟨rfl,_,rfl⟩ := pay.label real real' due due' pay'
      exact ⟨by simp [Exec.upd?,Exec.acc?,ev],by simp [Exec.fp,ev,Ev.fp]⟩
    · exact (no fits).elim
  | unit k j =>
    simp only [Ref.name,Prog.evAt,A.row,Option.bind_some,Option.map_eq_some_iff] at ev
    obtain ⟨b,here,_⟩ := ev
    rcases unit k j b here with ⟨w',n',s',_,real',due',pay',rfl⟩ | ⟨_,no⟩
    · obtain ⟨rfl,_,rfl⟩ := pay.label real real' due due' pay'
      exact v.index.signal name A.row here
    · exact (no fits).elim

/-- **What a returned wait is**: the wait for its laps' parity, on its word. -/
theorem waited {w : Word} {n : Nat} (ask : (ledger T).Ask w n e) : ∃ t m c r o sc x, At T e t m c r ∧ Asks ℓ w n t c.spot ∧ w.Real ℓ ∧ v.name e = .own t m 1 0 ∧
    G.ev e = .own t (t,m) 1 (.acc ⟨w.fp,.read (.strong o sc) (.wait (.parity (n % 2 == 0))) x⟩) := by
  obtain ⟨real,t,p,asks,hap⟩ := ask
  obtain ⟨m,c,r,A,rfl,name⟩ := hap.at_ T
  obtain ⟨⟨o,sc,d,b,call,par⟩,home,_⟩ := asked (x := data ((v.run t).st m)) real asks
  have run := A.took
  rw [call] at run
  have bd := Word.bounds real
  obtain ⟨a,x,rfl,_⟩ := Shape.wait (T.host.mbar .own (by omega) bd.1) run
  refine ⟨t,m,c,_,o,sc,x,A,asks,real,name,v.index.own name A.row ?_⟩
  simp [Word.fp,home,par]

end Lachesis.Fp4
