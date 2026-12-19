import Proofs.Kit.StepFacts
import Proofs.Kit.Barriers.Access.Classify

/-!
# How far a stalled thread has to be followed

Any contributing step present in the restriction has its preceding
thread events done, even when the first pending wait is relaxed. This
uses the model's own definition of an effect, including asynchronous
issues. The last record can contain both a post and a pending acquire.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}
  {name : {e // D e} → Name Th L} {t : Th} {n m k : Nat} {x : Ev L} {b : E}

theorem Needed.prior (hr : P.Runs runs) (he : P.Executes runs G) (hang : G.HangAt D)
    (hp : G.RestrictsTo D H) (hn : ∀ e, P.evAt runs (name e) = some ((H.ev e).mapE name))
    (h : Needed H name t n) (hb : G.ev b = .own t (t,m) k x) (lt : m < n) : D b := by
  have done {i : {e // D e}} {j o} (hi : H.ev i = .own t (t,n) j o)
      (eff : G.Effect i.val) (nw : ¬G.WriteOnly i.val) : D b :=
    he.upTo.done_before hang ⟨_,_,_,_,hb⟩ (he.upTo.order hb (hp.own_iff.mp hi) (.inl lt))
      i.property eff nw
  obtain ⟨a,u,j,l,hu,_,rec⟩ := h
  cases ha : H.ev a with
  | init => simp [Exec.upd?,Exec.acc?,ha] at hu
  | own t' r s y =>
    obtain ⟨n',l',rfl,hn',_⟩ := Prog.own_name hn ha
    rw [hn'] at rec
    rcases rec with h | h <;> cases h
    have hrw : H.Reads a ∧ H.Writes a := by
      cases y with
      | acc ac =>
        obtain ⟨_,op⟩ := ac
        cases op <;> simp [Exec.upd?,Exec.Reads,Exec.Writes,Exec.acc?,ha,Op.mapR,Op.reads,Op.writes] at hu ⊢
      | _ => simp [Exec.upd?,Exec.acc?,ha] at hu
    exact done ha (.inl ((hp.agree a).2.2.1.mp hrw.2)) fun ho => ho.2 ((hp.agree a).2.1.mp hrw.1)
  | unit i ac =>
    obtain ⟨t',n',j',l',_,_,hn',_,_,hi,_⟩ := Prog.unit_name hn ha
    rw [hn'] at rec
    rcases rec with h | h <;> cases h
    have iss : G.issueOf a.val = some i.val := by rw [Exec.issueOf,← hp.1 a,ha]; rfl
    obtain ⟨c,hc⟩ := he.issuer hr.1 _ _ iss
    have hi' := hn i
    rw [hi] at hi'
    obtain ⟨o,ho,_⟩ := Option.map_eq_some_iff.mp hi'
    have hio := Prog.ev_own hn hi ho
    rw [Exec.asyncOp,hp.own_iff.mp hio] at hc
    cases o <;> try contradiction
    exact done hio (.inr (.inr (.inl ⟨_,iss⟩)))
      (by simp [Exec.WriteOnly,Exec.Writes,Exec.acc?,hp.own_iff.mp hio])

end Lachesis.Flow.Barriers

/-! ## From checked live segments to the phase report -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog Front

variable {Th Cta Clu L E Q : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {G : Exec (ids Th Cta Clu L) E}
  {name : E → Name Th L} {runs : Th → List (StepOut L)}
  {words : Th → LocalWord → List L} {inp : Th → Inputs} {stop : Th → Nat}
  {tape : ∀ t, Tape (P.env t) (runs t)}

section
variable {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs} {i j k : Nat}
  {inputs : Inputs} {ps : List Pulse}

omit [DecidableEq L] [Inhabited L] in
theorem Segment.nth (h : Segment x inputs i j ps) (lo : i ≤ k) (hi : k < j) :
    ∃ xs, observe e inputs (x.st k) = some xs := by
  induction h with
  | nil => omega
  | cons _ ho _ ih =>
    rcases lo.eq_or_lt with rfl | lt
    · exact ⟨_,ho⟩
    exact ih lt hi

def untilLive (x : Tape e rs) (n : Nat) := if (x.st n).fault then n-1 else n

omit [DecidableEq L] [Inhabited L] in
theorem untilLive.live (x : Tape e rs) (le : i ≤ rs.length) : x.Live (untilLive x i) := by
  unfold untilLive
  split
  · rename_i h
    cases i with
    | zero => rw [x.start] at h; contradiction
    | succ i => exact x.live_of_lt le
  · exact ⟨le,by simpa using ‹¬(x.st i).fault = true›⟩

omit [DecidableEq L] [Inhabited L] in
theorem untilLive.failed (x : Tape e rs) (le : untilLive x i ≤ j) (lt : j < i) :
    (x.st (j+1)).fault = true := by
  unfold untilLive at le
  split at le
  · rwa [show j + 1 = i by omega]
  omega

end

theorem Includes.full (G : Exec (ids Th Cta Clu L) E) (name : E → Name Th L) :
    Includes (runs := runs) G name (fun t => (runs t).length) := fun _ _ h _ => h

theorem Includes.stall {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}
    {who : {e // D e} → Name Th L}
    (hr : P.Runs runs) (he : P.Executes runs G) (hang : G.HangAt D)
    (hp : G.RestrictsTo D H) (hn : ∀ e, P.evAt runs (who e) = some ((H.ev e).mapE who))
    {limit : Th → Nat}
    (ends : ∀ t, limit t = (runs t).length ∨
      ∃ b m k y, G.ev b = .own t (t,m) k y ∧ G.WaitsAt D b ∧ limit t = m + 1) :
    Includes (runs := runs) H who limit := by
  intro t n lt need
  rcases ends t with h | ⟨b,m,k,y,hb,hw,h⟩
  · rwa [h]
  rw [h]
  exact Nat.lt_succ_of_le (le_of_not_gt fun more => hw.1 (need.prior hr he hang hp hn hb more))

variable [DecidableEq Q] {s : Description Q} {d : KDecoded} {g : Schedule Q LocalWord Nat}

theorem Description.Evidence.report (h : s.Evidence d g)
    {limit : Th → Nat} (endAt : ∀ t, limit t ≤ (runs t).length)
    (covers : Includes (runs := runs) G name limit)
    (code : ∀ t, (P.env t).code = d.body)
    (placed : ∀ t, Addressed (P.env t) (inp t) (words t))
    (body : ∀ t, ∃ ps, Segment (tape t) (inp t) 0 (untilLive (tape t) (limit t)) ps)
    (sizes : ∀ t, Credits (P.env t) (inp t)) :
    ∃ f : Report Th L, f.Valid runs name G ∧ f.limit = limit ∧ f.atWord = words ∧
      (∀ t ps, Segment (tape t) (inp t) 0 (untilLive (tape t) (limit t)) ps → f.raw t = ps) ∧
      ∀ t, f.marks t = contacts (tape t) (inp t) 0 (untilLive (tape t) (limit t)) := by
  apply Report.of_tapes endAt covers (fun t => by unfold untilLive; split <;> omega)
  intro t n r hr use
  have hv := (tape t).step hr
  have hl := untilLive.live (tape t) (endAt t)
  dsimp only
  split
  · rename_i lt
    obtain ⟨ps,seg⟩ := body t
    obtain ⟨xs,ho⟩ := seg.nth (Nat.zero_le _) lt
    rw [ho,Option.getD_some]
    exact (placed t).step hv (hl.earlier lt).2 ho (sizes t)
  · rename_i ge
    have quiet := NoPost.failed hv (untilLive.failed _ (le_of_not_gt ge) use)
      (fun mem => h.supports (by rwa [← code t]))
    exact Emits.silent quiet.1 quiet.2

end Lachesis.Flow.Barriers

/-!
## Whole-warps on a single shared array

One word map and one control path per lane. Roles are the warps. The
winning lane is obtained from the execution. The path and length proof
can use it but cannot substitute an election on a different visit.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Front

variable {Q : Type} {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {g : Schedule Q LocalWord Nat} {v : String} {finish : Q}

def Crew.memberAt (c : Crew Q) (winner : Nat → Nat → Fin 32)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) :=
  c.lane (t.2.val / 32) (t.2.val % 32) (t.2.val % 32 == (winner t.1 (t.2.val/32)).val)

structure Blocks (s : Description Q) (d : KDecoded) (ℓ : KLaunch) (v : String) (finish : Q) : Prop where
  single : ℓ.cluster = (1,1,1)
  unpaired : d.paired = false
  aligned : Warp.Blk ℓ
  positive : 0 < ℓ.nthreads
  threads : ℓ.nthreads = 32*s.crew.roles
  widths : ∀ a, a < s.crew.roles → s.crew.size a = 32
  entry : ∀ (win : Nat → Nat → Fin 32) (t : Fin ℓ.nctas × Fin ℓ.nthreads),
    let l := s.crew.memberAt (ℓ := ℓ) win t
    l.inp.elected = (t.2.val % 32 == (win t.1 (t.2.val/32)).val) ∧
    l.inp.blockSize = ℓ.nthreads ∧ l.inp.window = ((ℓ.prog d).env t).window ∧
    (∃ bytes align init, (d.vars ℓ.dyn).vars.filter (·.space == .shared) =
      [⟨v,.shared,l.inp.base,bytes,align,init⟩]) ∧
    Arrives (fun _ => 0) ((ℓ.prog d).env t).start l.start ∧
    l.last s.sketch.start = false ∧ l.last finish

namespace Blocks
variable (h : Blocks s d ℓ v finish)

/-- The total extension beyond the block is irrelevant by the bounds
on the role and the lane of every actual packet and contact. -/
def thread (j : Fin ℓ.nctas) (a i : Nat) : Fin ℓ.nctas × Fin ℓ.nthreads :=
  (j,⟨(32*a+i) % ℓ.nthreads,Nat.mod_lt _ h.positive⟩)

theorem coords {a i : Nat} (j : Fin ℓ.nctas) (ha : a < s.crew.roles) (hi : i < s.crew.size a) :
    (h.thread j a i).2.val / 32 = a ∧ (h.thread j a i).2.val % 32 = i := by
  rw [h.widths a ha] at hi
  simp only [thread,Nat.mod_eq_of_lt (show 32*a+i < ℓ.nthreads from by rw [h.threads]; omega)]
  omega

theorem unique (j : Fin ℓ.nctas) {a b i l : Nat}
    (ha : a < s.crew.roles) (hb : b < s.crew.roles) (hi : i < s.crew.size a)
    (hl : l < s.crew.size b) (eq : h.thread j a i = h.thread j b l) : a = b ∧ i = l := by
  have p := h.coords j ha hi
  rw [eq] at p
  obtain ⟨x,y⟩ := h.coords j hb hl
  exact ⟨p.1.symm.trans x,p.2.symm.trans y⟩

include h in
theorem bounds (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    t.2.val/32 < s.crew.roles ∧ t.2.val%32 < s.crew.size (t.2.val/32) := by
  have ht := t.2.isLt.trans_eq h.threads
  have ha : t.2.val/32 < s.crew.roles := by omega
  exact ⟨ha,by rw [h.widths _ ha]; omega⟩

theorem cover (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    ∃ j a i, a < s.crew.roles ∧ i < s.crew.size a ∧ h.thread j a i = t := by
  obtain ⟨ha,hi⟩ := h.bounds t
  exact ⟨t.1,_,_,ha,hi,Prod.ext rfl (Fin.ext (by
    simpa only [thread,Nat.div_add_mod] using Nat.mod_eq_of_lt t.2.isLt))⟩

variable (win : Nat → Nat → Fin 32)
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {cuts : Fin ℓ.nctas × Fin ℓ.nthreads → List Q}

def wins (win : Nat → Nat → Fin 32) (j : Fin ℓ.nctas) (a : Nat) := (win j a).val

include h in
theorem addressed (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    Addressed ((ℓ.prog d).env t) (s.crew.memberAt (ℓ := ℓ) win t).inp (LocalWord.fp v t.1) := by
  obtain ⟨_,block,_,⟨_,_,_,single⟩,_⟩ := h.entry win t
  exact single_array h.single single block.symm (by rw [h.threads]; omega) t

variable [DecidableEq Q]

/-- Each lane has a predicted list of operands on this path. Only
the prefix through the chosen stop needs to come from real records. -/
structure Follows (s : Description Q) (g : Schedule Q LocalWord Nat) (finish : Q)
    (win : Nat → Nat → Fin 32)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat) (cuts : Fin ℓ.nctas × Fin ℓ.nthreads → List Q) : Prop where
  stop : ∀ t, limit t ≤ (runs t).length
  path : ∀ j, (g.start::cuts j).IsChain fun a b => b ∈ s.sketch.next a
  last : ∀ j, (cuts j).getLastD g.start = finish
  seen : ∀ t, let l := s.crew.memberAt (ℓ := ℓ) win t
    Transcript (tape t) l.inp 0 (untilLive (tape t) (limit t)) (l.operands g g.start (cuts t))
  sizes : ∀ t, Credits ((ℓ.prog d).env t) (s.crew.memberAt (ℓ := ℓ) win t).inp

variable {win} (ready : s.Evidence d g)
include h ready

theorem replayed (hr : (ℓ.prog d).Runs runs)
    (el : Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val))
    (stop : ∀ t, limit t ≤ (runs t).length)
    (path : ∀ t, (g.start::cuts t).IsChain fun a b => b ∈ s.sketch.next a)
    (last : ∀ t, (cuts t).getLastD g.start = finish)
    (choices : ∀ t, (s.crew.memberAt (ℓ := ℓ) win t).Directions g (tape t)
      (untilLive (tape t) (limit t)) g.start (cuts t) 0)
    (sizes : ∀ t, Credits ((ℓ.prog d).env t) (s.crew.memberAt (ℓ := ℓ) win t).inp) :
    Follows s g finish win tape limit cuts := by
  refine ⟨stop,path,last,?_,sizes⟩
  intro t l
  obtain ⟨ha,hi⟩ := h.bounds t
  obtain ⟨elected,_,window,_,start,first,finish⟩ := h.entry win t
  have live := untilLive.live (tape t) (stop t)
  obtain ⟨_,p,he,bc,all⟩ := ready.lanes
  obtain ⟨code,valid,_⟩ := program he
  have route := ready.visits (ready.start.symm ▸ Sketch.Reaches.start) (path t)
  apply Lane.actual (all l (s.crew.member ha hi _)) code valid window live
    (by rw [ready.start]; exact first) start route (by rw [last]; exact finish) (choices t)
  intro k guard i z lt hc hs active
  exact reply bc h.aligned hr.2.1 el elected (h.addressed win t).rank
    (lt.trans_le live.1) (live.earlier lt).2 hc hs active

theorem lane (route : Follows s g finish win tape limit cuts) (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    let x := tape t
    let l := s.crew.memberAt (ℓ := ℓ) win t
    let endAt := untilLive x (limit t)
    Observed (contacts x l.inp 0 endAt) ((g.expand g.start (cuts t)).flatMap
      (s.crew.portion (wins (ℓ := ℓ) win t.1) (t.2.val/32) (t.2.val%32))) ∧
    (∃ ys, Segment x l.inp 0 endAt ys ∧ ys <+: l.operands g g.start (cuts t)) ∧
    (Exited ((ℓ.prog d).env t) (x.st endAt) → (contacts x l.inp 0 endAt).map Prod.snd =
      (g.expand g.start (cuts t)).flatMap
        (s.crew.portion (wins (ℓ := ℓ) win t.1) (t.2.val/32) (t.2.val%32))) := by
  obtain ⟨ha,hi⟩ := h.bounds t
  exact ready.observed (wins (ℓ := ℓ) win t.1) ha hi (route.path t) (route.seen t)

end Blocks

end Lachesis.Flow.Barriers
