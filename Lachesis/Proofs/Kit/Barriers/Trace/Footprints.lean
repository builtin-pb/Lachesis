import Proofs.Kit.Barriers.Trace.Report

/-!
# One instruction at a time

Use only the live prefix of the tape. A record after it may emit a
meeting or be speculative, but cannot supply a present contribution.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L} {runs : Th → List (StepOut L)} {env : Th → Env Nat L}
  {words : Th → LocalWord → List L} {inp : Th → Inputs}
  {tape : ∀ t, Tape (env t) (runs t)} {stop limit : Th → Nat}

/-- The same observation as the chart, before removing initializations. -/
def Report.raw (f : Report Th L) (t : Th) :=
  (List.range' 0 (f.limit t)).flatMap (f.pulses t)

omit [DecidableEq L] [Inhabited L] in
private theorem Segment.raw {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
    {args : Inputs} {i j : Nat} {ps}
    (seg : Segment x args i j ps) {m : Nat} (stop : j ≤ m) :
    (List.range' i (m-i)).flatMap (fun n =>
      if n < j then (observe e args (x.st n)).getD [] else []) = ps := by
  induction seg with
  | nil =>
    apply List.flatMap_eq_nil_iff.mpr
    intro n hn
    obtain ⟨_,_,rfl⟩ := List.mem_range'.mp hn
    simp
  | @cons i j a b _ ho ht ih =>
    have lt := ht.le
    rw [show m-i = m-(i+1)+1 by omega,List.range'_succ,List.flatMap_cons]
    simp only [ite_eq_left (by omega : i < j),ho,Option.getD_some,ih stop]

/-- Only the advertised instructions or their suppressed guards can
supply a contact in this list. -/
theorem Report.of_tapes
    (endAt : ∀ t, limit t ≤ (runs t).length) (cover : Includes (runs := runs) G name limit)
    (len : ∀ t, stop t ≤ limit t)
    (record : ∀ t n r, (runs t)[n]? = some r → n < limit t →
      let pulses := if n < stop t then ((observe (env t) (inp t) ((tape t).st n)).getD []) else []
      ∃ z read, Emits r (words t) pulses z read) :
    ∃ f : Report Th L, f.Valid runs name G ∧ f.limit = limit ∧ f.atWord = words ∧
      (∀ t ps, Segment (tape t) (inp t) 0 (stop t) ps → f.raw t = ps) ∧
      ∀ t, f.marks t = contacts (tape t) (inp t) 0 (stop t) := by
  let ps t n := if n < stop t then ((observe (env t) (inp t) ((tape t).st n)).getD []) else []
  have records (t : Th) (n : Nat) :
      ∃ z read, ∀ r, (runs t)[n]? = some r →
        n < limit t → Emits r (words t) (ps t n) z read := by
    by_cases use : n < limit t
    · have hr := List.getElem?_eq_getElem (use.trans_le (endAt t))
      obtain ⟨z,a,he⟩ := record t n _ hr use
      exact ⟨z,a,by rintro _ h' _; rw [hr] at h'; cases h'; exact he⟩
    exact ⟨⟨.thread,0,0⟩,⟨0,[],.cta,.parity false,.leftover⟩,by intros; contradiction⟩
  choose entry read h using records
  refine ⟨⟨limit,words,ps,entry,read⟩,⟨endAt,cover,h⟩,rfl,rfl,?_,?_⟩
  · intro t ys seg
    exact seg.raw (len t)
  intro t
  let m := stop t
  let extra := limit t - m
  have eq : limit t = m + extra := (Nat.add_sub_of_le (len t)).symm
  simp only [marks,contacts]
  rw [eq, ← List.range'_append, Nat.one_mul, List.flatMap_append,Nat.sub_zero]
  simp only [ps]
  have ignored : (List.range' (0+m) extra).flatMap
      (fun n => (signals (if n < stop t then ((observe (env t) (inp t) ((tape t).st n)).getD []) else [])).map (n,·)) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro n hn
    obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hn
    simp [m,signals]
  rw [ignored,List.append_nil]
  apply List.flatMap_congr
  intro n hn
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hn
  rw [ite_eq_left (by simpa using hi)]

end Lachesis.Flow.Barriers

/-!
## The footprints of the actual contributors and acquires

The record proof places both kinds of access. A projection can omit
other words without changing the event at the retained contact.
-/

namespace Lachesis.Flow.Barriers.Report

open Exec.Protocol Prog

variable {Q Th Cta Clu L R E J : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {G : Exec (ids Th Cta Clu L) E}
  {f : Report Th L} {runs : Th → List (StepOut L)}
  {use : Th → List (Nat × Pulse)} {name : E → Name Th L} {th : Nat → Nat → Th} {win : Nat → Nat}
  {c : Crew Q} {code : EventList} {mode : LocalWord → Mode} {T : List (Stamp LocalWord Nat)}
  {bytes : LocalWord → List L} {a : E} {w : LocalWord}
  (hf : f.Valid runs name G) (inj : Function.Injective name)
  (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name))

include hf inj hn

theorem location (within : ∀ t, use t ⊆ f.marks t)
    (H : (f.chart use name th win).Reads c code runs G)
    (D : c.Indexed win code mode T)
    (same : ∀ r i, r < c.roles → i < c.size r → f.atWord (th r i) = bytes)
    (ha : let p := ((f.chart use name th win).layout c code G).plan mode T
          p.Arr w a ∨ p.Wait w a) : G.fp a = bytes w := by
  rcases ha with ⟨m,k,x,hx,rfl,_,hk,he⟩ | ⟨m,q,hq,rfl,_,⟨t,ht⟩,i,n,p,hi,hm,he⟩
  · obtain ⟨i,j,n,hl,hm,_⟩ := Chart.sent H D hx (D.cert.update hx hk) he
    have hp : (f.chart use name th win).post (th x.role i) n = some a := by
      simp only [Chart.layout,Option.bind_eq_bind,hl,Option.bind_some,hm] at he
      exact he
    have eq := (signal hf inj hn (within _ (List.mem_of_getElem? hm)) hp).2.2
    rw [same _ _ (Crew.fits.role_lt _ _ (D.fits _ hx)) (c.local_hit _ hl).1] at eq
    exact eq
  · have hw := Chart.waiting H D hq ht hi hm
    obtain ⟨_,_,hit,rec⟩ := checked hf (within _ (List.mem_of_getElem? hw))
    have eq := (rec.reads _ _ hit).byte
    change (f.read (th q.role i) n).fp = f.atWord (th q.role i) q.word at eq
    rw [same _ _ (Crew.fits.role_lt _ _ (D.fits _ hq)) hi] at eq
    unfold Chart.present at he
    rw [Exec.fp,he]
    exact eq

end Lachesis.Flow.Barriers.Report

/-! ## Placement of local and shared words -/

namespace Lachesis.Exec.Protocol

open Flow.Barriers

variable {I : Ids} [I.One] {W J E : Type} {G : Exec I E} {j : J} {w : W} {z : E}

/-- A physical placement, independent of the form of the issuer's
thread or of the order in which the words are used. Even a word whose
first access is a probe needs the full cover of its writes. -/
structure Located (p : J → Plan W E) (G : Exec I E) (bytes : J → W → List I.Loc) (keep : W → Bool) : Prop where
  atWord : ∀ {j w a}, (p j).Arr w a ∨ (p j).Wait w a → G.fp a = bytes j w
  retained : ∀ {j w}, (p j).Active w → keep w
  places : ∀ {a u j w l}, G.upd? a = some u → contribution u →
    keep w → G.In a l → l ∈ bytes j w → (p j).Arr w a

variable {p : J → Plan W E} {keep : W → Bool} {bytes : J → W → List I.Loc}

/-- Non-contributing accesses include the first probe of a parity wait.
Their footprints, publication and scope need checking too. -/
theorem Located.word (h : Located p G bytes keep) (retained : keep w)
    (update : ∀ {a}, (p j).Arr w a → ∃ u, Update G a u)
    (byte : ∃ l, l ∈ bytes j w)
    (home : G.fp z = bytes j w) (hw : G.Writes z) (fresh : ¬G.Reads z)
    (state : G.wv z = ((p j).mode w).state 0 ∅)
    (writes : ∀ a, G.Writes a → G.Overlap a z →
      G.IsInit a ∧ ¬G.IsInit z ∨ a = z ∨ ∃ u, G.upd? a = some u ∧ contribution u)
    (reads : ∀ b, G.Reads b → G.SameFp b z → ¬G.IsInit b →
      (G.IsInit z ∨ G.Cause z b) ∧ G.strong b ∧ G.proxy b = .generic)
    (scope : ∀ a b, G.Reads a → G.SameFp a z → G.Reads b → G.SameFp b z →
      G.strong a → G.ScopeIncludes a b) : (p j).Word G w z := by
  have same {a} (ha : (p j).Arr w a ∨ (p j).Wait w a) : G.SameFp a z :=
    fun l => by rw [Exec.In,Exec.In,h.atWord ha,home]
  refine ⟨by simpa [Exec.In,home] using byte,hw,fresh,state,?_,fun b hb he hn => (reads b hb he hn).1,
    fun _ ha => same (.inl ha),fun _ hb => same (.inr hb),?_⟩
  · intro a ha ov
    rcases writes a ha ov with hi | eq | ⟨u,hu,hc⟩
    · exact .inl hi
    · exact .inr (.inl eq)
    obtain ⟨l,hl,hz⟩ := ov
    rw [Exec.In,home] at hz
    exact .inr (.inr (h.places hu hc retained hl hz))
  · intro a ha b hb he hn
    have ha' := same (.inl ha)
    obtain ⟨u,_,_,_,_,hit,_⟩ := update ha
    have ar : G.Reads a := by simp [Exec.Reads,hit,Op.reads]
    have ani : ¬G.IsInit a := by rintro ⟨_,_,hi⟩; simp [Exec.acc?,hi] at hit
    obtain ⟨_,as',ap⟩ := reads _ ar ha' ani
    obtain ⟨_,bs,bp⟩ := reads _ hb he hn
    exact ⟨.inr ⟨scope _ _ ar ha' hb he as',scope _ _ hb he ar ha' bs⟩,ap.trans bp.symm,
      fun _ _ => ⟨fun l => (ha' l).trans (he l).symm,by simp⟩⟩

theorem Layout.Accounts.arrives {A : Type} {f : Layout W A E} {mode : W → Mode}
    {T : List (Stamp W A)} (h : f.Accounts mode T G) (c : Stamp.Checked mode T)
    {a : E} (ha : (f.plan mode T).Arr w a) : ∃ u, Update G a u := by
  obtain ⟨_,_,x,hx,_,_,hk,hs⟩ := ha
  exact ⟨_,h.update hx hk (c.update hx hk) hs⟩

end Lachesis.Exec.Protocol
