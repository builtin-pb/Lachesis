import Kernels.Cast.Pipeline.Story
import Proofs.Kit.Round

/-! # Bars cut time

All the threads of a block run the same `bar.sync` lines. An event at a line below a bar's comes before every event of
the block at a line above it: which side of the bar a line is on is a comparison of numbers. -/

namespace Lachesis.Pipeline
open Front Flow Exec

variable {ℓ : KLaunch} {d : KDecoded}

section Places
variable {t : Thread ℓ} {w : Win} {al k n : Nat} {l : Loc} {ls : List Loc}

theorem bytes_mem {L : Type} {e : Env Nat L} {ls : List L} {l : L} (h : e.bytes w al k n = some ls) (hl : l ∈ ls) :
    ∃ j < k, e.locate w 1 (n+j) = some l := by
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,hj,hl⟩ := List.mem_iff_getElem.mp hl
  have := Warp.mapM_getElem h j
  rw [List.getElem?_range (by have := Warp.mapM_length h; rw [List.length_range] at this; omega)] at this
  exact ⟨j,by have := Warp.mapM_length h; rw [List.length_range] at this; omega,by simpa [hl,List.getElem?_eq_getElem hj] using this.symm⟩

/-- An address names a byte or a cell, never an object's word. -/
theorem locate_object (h : ((ℓ.prog d).env t).locate w al n = some l) :
    (∀ c b, l ≠ .bar c b) ∧ ∀ c v m, l ≠ .meet c v full m := by
  have byte {V : Vars} {c t : Nat} {sp : Space} {al n : Nat} {l : Loc} (h : V.locate c t sp al n = some l) :
      ∃ v p b, l = .byte v p b := by
    obtain ⟨v,-,h⟩ := List.exists_of_findSome?_eq_some h
    split at h <;> cases h
    exact ⟨_,_,_,rfl⟩
  have named {V : Vars} {K : Clusters} {c t : Nat} {w : Win} {al n : Nat} {l : Loc} (h : V.locateIn K c t w al n = some l) :
      (∃ v p b, l = .byte v p b) ∨ ∃ c r q, l = .cell c r q := by
    by_cases gen : w = .generic
    · subst gen
      rw [Vars.locateIn_generic] at h
      split at h
      · exact .inl (byte h)
      · split at h <;> exact .inl (byte h)
    unfold Vars.locateIn at h
    split at h
    · exact (gen rfl).elim
    · split at h
      · exact .inl (byte h)
      · cases h
    · split at h
      · cases h; exact .inr ⟨_,_,_,rfl⟩
      · cases h
    · exact .inl (byte h)
    · split at h
      · exact .inl (byte h)
      · cases h
  have heap {al n : Nat} {l : Loc} (h : ℓ.allocLoc al n = some l) : ∃ k b, l = .heap k b := by
    unfold KLaunch.allocLoc at h
    split at h
    · obtain ⟨z,-,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨-,h⟩ := Option.ite_none_right_eq_some.mp h
      cases h
      exact ⟨_,_,rfl⟩
    · cases h
  suffices (∃ v p b, l = .byte v p b) ∨ (∃ c r q, l = .cell c r q) ∨ ∃ k b, l = .heap k b by
    rcases this with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;> exact ⟨nofun,nofun⟩
  change ℓ.locate d t.1 t.2 w al n = some l at h
  unfold KLaunch.locate at h
  split at h
  · dsimp only at h
    split at h
    · rename_i h'; cases h; exact (named h').imp_right .inl
    · exact .inr (.inr (heap h))
  · dsimp only at h
    split at h
    · rename_i h'; cases h; exact (named h').imp_right .inl
    · exact .inr (.inr (heap h))
  · exact (named h).imp_right .inl

end Places

namespace Act
variable {L : Type} {e : Env Nat L} {s : State} {y : Nat} {r : StepOut L} {l : L}

/-- Everything a line touches but a barrier's word is its warp's word or a byte an address names. -/
theorem own_places {a : Act Nat} (h : a.Record e s y r) (nb : a ≠ .bar) :
    ∀ st ∈ r.own, ∀ x ∈ st, ∀ l ∈ x.fp, l = e.meet full s.meets ∨ ∃ w n, e.locate w 1 n = some l := by
  have at_ {w al k n ls} (h : e.bytes w al k n = some ls) {l} (hl : l ∈ ls) : l = e.meet full s.meets ∨ ∃ w n, e.locate w 1 n = some l := by
    obtain ⟨j,-,h⟩ := bytes_mem h hl; exact .inr ⟨_,_,h⟩
  cases a <;> simp only [Record] at h
  case bar => exact (nb rfl).elim
  case shuffle => obtain ⟨mt,rfl,-⟩ := h; simp [syncEvs,meetEv,Ev.fp]
  case alu => obtain ⟨rfl,-⟩ := h; simp
  case load => obtain ⟨fp,v,hb,-,rfl⟩ := h; simpa [Ev.fp] using fun l => at_ hb
  case store => obtain ⟨fp,hb,rfl⟩ := h; simpa [Ev.fp] using fun l => at_ hb
  case raise => obtain ⟨fp,v,hb,rfl⟩ := h; simpa [Ev.fp] using fun l => at_ hb
  case init => obtain ⟨fp,c,hb,-,rfl⟩ := h; simpa [Ev.fp] using fun l => at_ hb
  case arrive => obtain ⟨fp,v,hb,rfl⟩ := h; simpa [Ev.fp] using fun l => at_ hb
  case wait => obtain ⟨fp,v,w,hb,rfl⟩ := h; simpa [Ev.fp] using fun l => at_ hb
  case inval => obtain ⟨fp,v,hb,rfl⟩ := h; simpa [Ev.fp] using fun l => at_ hb
  case fill => obtain ⟨_,_,_,_,_,-,-,-,rfl⟩ := h; simp [tileRec,Ev.fp]
  case drain => obtain ⟨_,_,_,-,-,rfl⟩ := h; simp [storeRec,Ev.fp]
  all_goals subst h; simp [Ev.fp]

theorem unit_places {a : Act Nat} (h : a.Record e s y r) :
    ∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, ∃ w n, e.locate w 1 n = some l := by
  have at_ {w al k n ls} (h : e.bytes w al k n = some ls) {l} (hl : l ∈ ls) : ∃ w n, e.locate w 1 n = some l := by
    obtain ⟨j,-,h⟩ := bytes_mem h hl; exact ⟨_,_,h⟩
  cases a <;> simp only [Record] at h
  case bar => obtain ⟨_,_,_,rfl⟩ := h; simp
  case shuffle => obtain ⟨mt,rfl,-⟩ := h; simp
  case alu => obtain ⟨rfl,-⟩ := h; simp
  case load => obtain ⟨fp,v,hb,-,rfl⟩ := h; simp
  case store => obtain ⟨fp,hb,rfl⟩ := h; simp
  case raise => obtain ⟨fp,v,hb,rfl⟩ := h; simp
  case init => obtain ⟨fp,c,hb,-,rfl⟩ := h; simp
  case arrive => obtain ⟨fp,v,hb,rfl⟩ := h; simp
  case wait => obtain ⟨fp,v,w,hb,rfl⟩ := h; simp
  case inval => obtain ⟨fp,v,hb,rfl⟩ := h; simp
  case fill =>
    obtain ⟨_,_,_,_,_,h1,h2,h3,rfl⟩ := h
    simp only [tileRec,Access.signal,List.isEmpty_nil,ite_true,List.append_nil,forall_eq,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp]
    exact ⟨fun l => at_ h1,fun l => at_ h2,fun l => at_ h3⟩
  case drain =>
    obtain ⟨_,_,_,h1,h2,rfl⟩ := h
    simp only [storeRec,forall_eq,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp]
    exact ⟨fun l => at_ h1,fun l => at_ h2⟩
  all_goals subst h; simp

end Act

variable {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}

namespace Story
variable (S : Story ℓ d runs) {t t' : Thread ℓ} {i j k p q : Nat} {a : Act Term} {r : StepOut Loc} {x y : Ev Loc} {e f : E}

/-- The threads of block `u` meet at the lines `B`. -/
structure Meets (u : Nat) (B : List Nat) : Prop where
  lines : ∀ t : Thread ℓ, t.1.val = u → ∀ p, (p,Act.bar) ∈ S.w t ↔ p ∈ B
  up : B.Pairwise (· < ·)

/-- An event present has the arrivals and waits of the bars before it present. -/
def Kept (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) (u : Nat) : Prop :=
  ∀ ⦃t : Thread ℓ⦄ ⦃p k x e⦄, t.1.val = u → S.Own G name t p k x e → ∀ ⦃i q r⦄, S.Row t i q .bar r → q < p →
    ∀ ⦃k x⦄, 2 ≤ k → (r.own[k]?).bind (·[0]?) = some x → ∃ e', name e' = .own t i k 0

/-- The line an event is of, its own or its copy's. -/
def lineOf (name : E → Name (Thread ℓ) Loc) (e : E) : Nat := match name e with
  | .own t i _ _ | .unit t i _ _ => ((S.tape t).st i).pc
  | _ => 0

/-- How many of the bars lie below an event. -/
def round (name : E → Name (Thread ℓ) Loc) (B : List Nat) (e : E) : Nat := (B.filter (· < S.lineOf name e)).length

variable {S}

theorem Own.line (h : S.Own G name t p k x e) : S.lineOf name e = p := by
  obtain ⟨i,j,a,r,row,-,hn,-⟩ := h
  rw [lineOf,hn]; exact row.line

/-- An event at a block's barrier is an arrival or a wait of one of the bars. -/
theorem bar_cases (P : Part d runs G name) {u : Nat} (hl : G.In e (.bar u 0)) (hi : ¬G.IsInit e) :
    ∃ t p i r mt v w, t.1.val = u ∧ S.Row t i p .bar r ∧
      r = ⟨syncEvs ((ℓ.prog d).env t) ((S.tape t).st i) full 0 false mt ++
        barEvs (.bar u 0) (0,none) 0 ((ℓ.prog d).env t).ctaSize (weight ((ℓ.prog d).env t)) true v w,[]⟩ ∧
      (name e = .own t i 2 0 ∧ G.ev e = .own t (t,i) 2 (.acc ⟨[.bar u 0],.rmw (.strong (.relaxed,.release) .cta)
          (.bar (0,none) 0 ((ℓ.prog d).env t).ctaSize (weight ((ℓ.prog d).env t))) none v⟩) ∨
        name e = .own t i 3 0 ∧ G.ev e = .own t (t,i) 3 (.acc ⟨[.bar u 0],.read (.strong .acquire .cta) (.wait (.past v.phase)) w⟩)) := by
  cases he : G.ev e with
  | init l v => exact (hi ⟨l,v,he⟩).elim
  | unit f b =>
    obtain ⟨t,i,k,j,p,a,r,b0,row,-,-,hb,eq⟩ := S.unit_cases P he
    obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp hb
    have : Loc.bar u 0 ∈ b0.fp := by
      rw [← congrArg Access.fp eq]; simpa [Exec.In,Exec.fp,he] using hl
    obtain ⟨w,n,h⟩ := Act.unit_places row.record _ (List.mem_of_getElem? hu) _ (List.mem_of_getElem? hb) _ this
    exact ((locate_object h).1 _ _ rfl).elim
  | own t s k x =>
    have hx : Loc.bar u 0 ∈ x.fp := by simpa [Exec.In,Exec.fp,he] using hl
    rcases S.own_cases P he with ⟨m,hm⟩|⟨i,j,p,a,r,rfl,row,hn,hx'⟩
    · rw [hm] at hx; simp at hx
    obtain ⟨st,hs,hx'⟩ := Option.bind_eq_some_iff.mp hx'
    by_cases nb : a.map (Term.eval (S.ρ t)) = .bar
    · have ha : a = .bar := by cases a <;> simp [Act.map] at nb ⊢
      subst ha
      obtain ⟨mt,v,w,rfl⟩ := row.record
      have home : ((ℓ.prog d).env t).bar = .bar t.1 := rfl
      rw [home] at hs
      simp only [syncEvs,barEvs,ite_true,List.cons_append,List.nil_append] at hs
      match k, hs with
      | 0, hs =>
        cases hs
        match j, hx' with
        | 0, hx' => cases hx'; simp [meetEv,Ev.fp,Warp.env_meet] at hx
        | 1, hx' => cases hx'; simp [Ev.fp,Warp.env_meet] at hx
      | 1, hs =>
        cases hs
        match j, hx' with
        | 0, hx' => cases hx'; simp [Ev.fp,Warp.env_meet] at hx
      | 2, hs =>
        cases hs
        match j, hx' with
        | 0, hx' =>
          cases hx'
          obtain rfl : u = t.1 := by simpa [Ev.fp] using hx
          exact ⟨t,p,i,_,mt,v,w,rfl,row,rfl,.inl ⟨hn,rfl⟩⟩
      | 3, hs =>
        cases hs
        match j, hx' with
        | 0, hx' =>
          cases hx'
          obtain rfl : u = t.1 := by simpa [Ev.fp] using hx
          exact ⟨t,p,i,_,mt,v,w,rfl,row,rfl,.inr ⟨hn,rfl⟩⟩
    · rcases Act.own_places row.record nb _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx') _ hx with h|⟨w,n,h⟩
      · cases h
      · exact ((locate_object h).1 _ _ rfl).elim

/-- Two bars with as many bars below them are one. -/
theorem rank_inj {B : List Nat} (up : B.Pairwise (· < ·)) {p q : Nat} (hp : p ∈ B) (hq : q ∈ B)
    (eq : (B.filter (· < p)).length = (B.filter (· < q)).length) : p = q := by
  have lt {p q : Nat} (hp : p ∈ B) (l : p < q) : (B.filter (· < p)).length < (B.filter (· < q)).length := by
    have once : (p :: B.filter (· < p)).Nodup :=
      List.nodup_cons.mpr ⟨by simp,(up.imp fun h => h.ne).filter _⟩
    have sub : p :: B.filter (· < p) ⊆ B.filter (· < q) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact List.mem_filter.mpr ⟨hp,by simpa using l⟩
      · obtain ⟨hz,lt⟩ := List.mem_filter.mp hz
        exact List.mem_filter.mpr ⟨hz,by simpa using (of_decide_eq_true lt).trans l⟩
    exact Nat.lt_of_succ_le (List.subperm_of_subset once sub).length_le
  rcases Nat.lt_trichotomy p q with l|l|l
  · exact absurd eq (lt hp l).ne
  · exact l
  · exact absurd eq (lt hq l).ne'

/-- A bar with one below it follows another: the last of those. -/
private theorem rank_prev {B : List Nat} (up : B.Pairwise (· < ·)) {p : Nat} (pos : 0 < (B.filter (· < p)).length) :
    ∃ q ∈ B, q < p ∧ (B.filter (· < q)).length + 1 = (B.filter (· < p)).length := by
  have ne := List.length_pos_iff.mp pos
  have mem := List.getLast_mem ne
  obtain ⟨hB,lt⟩ := List.mem_filter.mp mem
  have lt := of_decide_eq_true lt
  refine ⟨_,hB,lt,?_⟩
  set q := (B.filter (· < p)).getLast ne
  have split := List.dropLast_append_getLast ne
  have ord := up.filter (· < p)
  rw [← split,List.pairwise_append] at ord
  have two : B.filter (· < q) = (B.filter (· < p)).filter (· < q) := by
    rw [List.filter_filter]
    exact List.filter_congr fun z _ => by simp; omega
  rw [two,← split,List.filter_append,List.length_append,List.length_append,
    List.filter_eq_self.mpr fun z hz => decide_eq_true (ord.2.2 z hz _ (List.mem_singleton_self _))]
  simp [q]

theorem arrival_row (P : Part d runs G name) {u n w' : Nat} {t : Thread ℓ} (ha : G.Arrives (.bar u 0) 0 n w' t e) :
    ∃ p i r mt v w, t.1.val = u ∧ S.Row t i p .bar r ∧
      r = ⟨syncEvs ((ℓ.prog d).env t) ((S.tape t).st i) full 0 false mt ++
        barEvs (.bar u 0) (0,none) 0 ((ℓ.prog d).env t).ctaSize (weight ((ℓ.prog d).env t)) true v w,[]⟩ ∧ name e = .own t i 2 0 := by
  obtain ⟨s,k,v,he⟩ := ha
  obtain ⟨t',p,i,r,mt,v,w,hu,row,eq,⟨hn,he'⟩|⟨-,he'⟩⟩ := bar_cases (S := S) P (e := e) (u := u) (by simp [Exec.In,Exec.fp,he,Ev.fp]) (by simp [Exec.IsInit,he])
  · rw [he] at he'; cases he'
    exact ⟨p,i,r,mt,_,w,hu,row,eq,hn⟩
  · rw [he] at he'; cases he'

theorem Row.lineOf (h : S.Row t i p a r) (hn : name e = .own t i k j) : S.lineOf name e = p := by
  rw [Story.lineOf,hn]; exact h.line

/-- **The block's barrier word**, its arrivals numbered by their lines. -/
theorem Meets.word {u : Nat} {B : List Nat} (M : S.Meets u B) (P : Part d runs G name) (keep : S.Kept G name u)
    (hu : u < ℓ.nctas) :
    G.BarWord (.bar u 0) u 0 (32 * ((ℓ.nthreads + 31) / 32)) (fun t => weight ((ℓ.prog d).env t)) (S.round name B) where
  init w hi hl := by
    obtain ⟨l,v,he⟩ := hi
    obtain rfl : l = .bar u 0 := by simpa [Exec.In,Exec.fp,he,eq_comm] using hl
    have h := P.at_ w
    rw [he] at h
    rw [Exec.wv,he]
    cases hn : name w with
    | init l =>
      rw [hn] at h
      simp only [Prog.evAt,Event.mapE,Option.some.injEq,Event.init.injEq] at h
      rw [← h.2,h.1]; rfl
    | own => rw [hn] at h; simp [Prog.evAt,Event.mapE] at h
    | unit => rw [hn] at h; simp [Prog.evAt,Event.mapE,Option.bind_eq_some_iff] at h
  acc e hl hi := by
    obtain ⟨t,p,i,r,mt,v,w,hu,row,-,⟨-,he⟩|⟨-,he⟩⟩ := bar_cases (S := S) P hl hi
    · exact ⟨t,by rw [P.cta]; exact hu,.inl ⟨_,_,v,he⟩⟩
    · exact ⟨t,by rw [P.cta]; exact hu,.inr ⟨_,_,_,_,he⟩⟩
  bound := ⟨B.length+1,fun _ a _ => Nat.lt_succ_of_le (List.length_filter_le _ _)⟩
  one t a a' ha ha' eq := by
    obtain ⟨p,i,r,_,_,_,hu,row,-,hn⟩ := arrival_row (S := S) P ha
    obtain ⟨p',i',r',_,_,_,-,row',-,hn'⟩ := arrival_row (S := S) P ha'
    unfold Story.round at eq
    rw [row.lineOf hn,row'.lineOf hn'] at eq
    obtain rfl := rank_inj M.up ((M.lines t hu p).mp row.act) ((M.lines t hu p').mp row'.act) eq
    rw [← (row.same row').1] at hn'
    exact P.inj (hn.trans hn'.symm)
  prev t a ha pos := by
    obtain ⟨p,i,r,_,_,_,hu,row,rfl,hn⟩ := arrival_row (S := S) P ha
    unfold Story.round at pos ⊢
    rw [row.lineOf hn] at pos ⊢
    obtain ⟨q,hq,lt,eq⟩ := rank_prev M.up pos
    obtain ⟨j,-,r',row'⟩ := row.ran ((M.lines t hu q).mpr hq) lt
    obtain ⟨mt,v,w,rfl⟩ := row'.record
    have home : ((ℓ.prog d).env t).bar = .bar t.1 := rfl
    have own := row.own P (k := 2) (j := 0) rfl hn
    obtain ⟨a',ha'⟩ := keep hu own row' lt (show 2 ≤ 2 from le_rfl) rfl
    obtain ⟨b,hb⟩ := keep hu own row' lt (show 2 ≤ 3 by decide) rfl
    have ea := row'.own P (k := 2) (j := 0) rfl ha'
    have eb := row'.own P (k := 3) (j := 0) rfl hb
    obtain ⟨_,_,_,_,-,-,-,va⟩ := id ea
    obtain ⟨_,_,_,_,-,-,-,vb⟩ := id eb
    rw [home,hu] at va vb
    have : G.rv a' = v := by simp [Exec.rv,Exec.acc?,va]
    exact ⟨a',b,⟨_,_,v,va⟩,by rw [row'.lineOf ha']; exact eq,this ▸ ⟨_,_,_,vb⟩,ea.po P eb (.inr ⟨rfl,by decide⟩),eb.po P own (.inl lt)⟩
  pos t _ := weight_pos _
  sum := by
    let c : Fin ℓ.nctas := ⟨u,hu⟩
    rw [← Lachesis.weight_sum (d := d) u]
    have ht (t : Thread ℓ) : G.cta t = t.1.val := by rw [P.cta]; rfl
    have mem t := @Finset.mem_filter _ (G.cta · = u) (fun _ => Classical.propDecidable _) Finset.univ t
    refine Finset.sum_nbij' (fun t => t.2) (fun q => (c,q)) (fun t _ => Finset.mem_univ _)
      (fun q _ => (mem _).2 ⟨Finset.mem_univ _,ht _⟩) (fun t hm => ?_) (fun q _ => rfl) (fun t hm => ?_)
    · rw [mem,ht] at hm; exact Prod.ext (Fin.ext hm.2.symm) rfl
    · rw [mem,ht] at hm; rw [← hm.2]; rfl

/-- **Bars cut time**: an event of the block at a line below a bar's precedes one at a line above it. -/
theorem Meets.cut {u : Nat} {B : List Nat} (M : S.Meets u B) (P : Part d runs G name) (keep : S.Kept G name u)
    (ad : G.Admitted) (h : S.Own G name t p k x e) (h' : S.Own G name t' q j y f) (hu : t.1.val = u) (hu' : t'.1.val = u)
    {β : Nat} (hβ : β ∈ B) (lt : p < β) (gt : β < q) (hx : G.tcgen05 e = false) (hy : G.tcgen05 f = false) :
    G.BasePath e f := by
  have W := M.word P keep (hu ▸ t.1.isLt)
  obtain ⟨_,_,_,_,row',-,-,-⟩ := id h'
  obtain ⟨j',-,r',bar⟩ := row'.ran ((M.lines t' hu' β).mpr hβ) gt
  obtain ⟨mt,v,w,rfl⟩ := bar.record
  have home : ((ℓ.prog d).env t').bar = .bar t'.1 := rfl
  obtain ⟨a',ha'⟩ := keep hu' h' bar gt (show 2 ≤ 2 from le_rfl) rfl
  obtain ⟨b,hb⟩ := keep hu' h' bar gt (show 2 ≤ 3 by decide) rfl
  have ea := bar.own P (k := 2) (j := 0) rfl ha'
  have eb := bar.own P (k := 3) (j := 0) rfl hb
  obtain ⟨_,_,_,_,-,-,-,va⟩ := id ea
  obtain ⟨_,_,_,_,-,-,-,vb⟩ := id eb
  rw [home,hu'] at va vb
  have arr : G.Arrives (.bar u 0) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight ((ℓ.prog d).env t')) t' a' := ⟨_,_,v,va⟩
  have wait : G.WaitsOn (.bar u 0) (S.round name B a') t' b := by
    rw [← W.phase ad arr]
    have : G.rv a' = v := by simp [Exec.rv,Exec.acc?,va]
    exact this ▸ ⟨_,_,_,vb⟩
  have hr : S.round name B a' = (B.filter (· < β)).length := by rw [Story.round,bar.lineOf ha']
  -- the first event's thread arrived at the same bar
  obtain ⟨a,ha,same⟩ := W.arrived ad wait t (by rw [P.cta]; exact hu)
  obtain ⟨p',i,r,mt',v',w',-,row,rfl,hn⟩ := arrival_row (S := S) P ha
  have eq : p' = β := rank_inj M.up ((M.lines t hu p').mp row.act) hβ (by
    rw [← hr,← same,Story.round,row.lineOf hn])
  subst eq
  have own := row.own P (k := 2) (j := 0) rfl hn
  have sync := W.sync ad ha wait same.le
  obtain ⟨_,_,_,_,-,-,-,vo⟩ := id own
  have plain {z : E} {t s k op} (hz : G.ev z = .own t s k (.acc ⟨[.bar u 0],op⟩)) (no : ∀ s u b v, op = .rmw s u b v → ∃ k x n w, u = .bar k x n w) :
      G.tcgen05 z = false ∧ ¬G.IsRestrictedFence z := by
    constructor
    · unfold Exec.tcgen05
      rw [hz]
      cases op <;> try rfl
      obtain ⟨_,_,_,_,rfl⟩ := no _ _ _ _ rfl
      rfl
    · rintro ⟨_,_,_,_,hz'⟩; rw [hz] at hz'; cases hz'
  obtain ⟨_,_,_,hz⟩ := ha
  obtain ⟨p1,n1⟩ := plain hz (by rintro _ _ _ _ h; cases h; exact ⟨_,_,_,_,rfl⟩)
  obtain ⟨p2,n2⟩ := plain vb (by rintro _ _ _ _ h; cases h)
  have s1 : G.BaseEdge e a := (Exec.CausalPo.ordinary (h.po P own (.inl lt)) hx p1).edge
  have s2 : G.BaseEdge a b := Exec.Sync.edge sync n1 n2
  have s3 : G.BaseEdge b f := (Exec.CausalPo.ordinary (eb.po P h' (.inl gt)) p2 hy).edge
  exact .tail (.tail (.single s1) s2) s3

end Story
end Lachesis.Pipeline
