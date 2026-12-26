import Tools.ExtendRel

/-!
# An execution and a line that fails at a thread's end

An admitted execution stays admitted when the last line of a thread that goes on no further fails there (`Exec.fail`,
`Admitted.fail`). The failure is the thread's last event and no access, fence, wait, issue or exit, so no relation leads
from it (`Down`), and between the other events each is what it was.
-/

namespace Lachesis.Exec

variable {I : Ids} {E : Type} {G : Exec I E} {t : I.Th} {r : I.Rec} {a b c : E} {x y : Option E}

/-- `G` with one more event: the failure of thread `t`'s record `r`. -/
def fail (G : Exec I E) (t : I.Th) (r : I.Rec) : Exec I (Option E) :=
  { G with
    ev := fun | some e => (G.ev e).mapE some | none => .own t r 0 .fail
    rf := fun | some a, l, some b => G.rf a l b | _, _, _ => False
    co := fun | some a, some b => G.co a b | _, _ => False
    sc := fun | some a, some b => G.sc a b | _, _ => False }

@[local simp] private theorem ev_none : (G.fail t r).ev none = .own t r 0 .fail := rfl
@[local simp] private theorem ev_some : (G.fail t r).ev (some a) = (G.ev a).mapE some := rfl
@[local simp] private theorem rf_some {l} : (G.fail t r).rf (some a) l (some b) = G.rf a l b := rfl
@[local simp] private theorem rf_none {l} : (G.fail t r).rf none l y = False := by cases y <;> rfl
@[local simp] private theorem rf_none' {l} : (G.fail t r).rf x l none = False := by cases x <;> rfl
@[local simp] private theorem co_some : (G.fail t r).co (some a) (some b) = G.co a b := rfl
@[local simp] private theorem co_none : (G.fail t r).co none y = False := by cases y <;> rfl
@[local simp] private theorem co_none' : (G.fail t r).co x none = False := by cases x <;> rfl
@[local simp] private theorem sc_some : (G.fail t r).sc (some a) (some b) = G.sc a b := rfl
@[local simp] private theorem sc_none : (G.fail t r).sc none y = False := by cases y <;> rfl
@[local simp] private theorem sc_none' : (G.fail t r).sc x none = False := by cases x <;> rfl

@[local simp] private theorem space_eq : (G.fail t r).space = G.space := rfl
@[local simp] private theorem home_eq : (G.fail t r).home = G.home := rfl
@[local simp] private theorem clu_eq : (G.fail t r).clu = G.clu := rfl
@[local simp] private theorem cta_eq : (G.fail t r).cta = G.cta := rfl
@[local simp] private theorem answer_eq : (G.fail t r).answer = G.answer := rfl

attribute [local simp] Option.exists Option.forall

@[local simp] private theorem mapE_own {e : Event I E} {t r k x} : e.mapE (some : E → Option E) = .own t r k x ↔ e = .own t r k x := by
  cases e <;> simp [Event.mapE]
@[local simp] private theorem mapE_init {e : Event I E} {l v} : e.mapE (some : E → Option E) = .init l v ↔ e = .init l v := by
  cases e <;> simp [Event.mapE]

local macro "ev_cases " t:term : tactic => `(tactic|
  (cases $t:term with
    | init l v => rfl
    | own t r k x =>
      cases x with
      | acc a => cases a with | mk fp op => first | rfl | (cases op <;> rfl)
      | fence fn => first | rfl | (cases fn <;> rfl)
      | asyncWait d => first | rfl | (cases d <;> rfl)
      | _ => rfl
    | unit i a => cases a with | mk fp op => first | rfl | (cases op <;> rfl)))

/-- The same, for a fact read off the event and its access. -/
local macro "ev_acc " t:term ", " a:term : tactic => `(tactic|
  (cases $t:term with
    | own t r k x => cases x with
      | fence fn => cases fn <;> cases $a:term <;> simp [Event.mapE]
      | _ => cases $a:term <;> simp [Event.mapE]
    | _ => cases $a:term <;> simp [Event.mapE]))

@[local simp] private theorem acc_none : (G.fail t r).acc? none = none := rfl
@[local simp] private theorem acc_some : (G.fail t r).acc? (some a) = (G.acc? a).map fun o => ⟨o.1, o.2.mapR some⟩ := by
  unfold acc?; rw [ev_some]; ev_cases G.ev a
@[local simp] private theorem fp_none : (G.fail t r).fp none = [] := by unfold fp; rw [ev_none]; cases I.host.mapped <;> rfl
@[local simp] private theorem fp_some : (G.fail t r).fp (some a) = G.fp a := by unfold fp; rw [ev_some]; ev_cases G.ev a
@[local simp] private theorem address_some : (G.fail t r).address (some a) = G.address a := by unfold address; rw [ev_some]; ev_cases G.ev a
@[local simp] private theorem issueOf_none : (G.fail t r).issueOf none = none := rfl
@[local simp] private theorem issueOf_some : (G.fail t r).issueOf (some a) = (G.issueOf a).map some := by unfold issueOf; rw [ev_some]; ev_cases G.ev a
@[local simp] private theorem asyncOp_none : (G.fail t r).asyncOp none = none := rfl
@[local simp] private theorem asyncOp_some : (G.fail t r).asyncOp (some a) = G.asyncOp a := by unfold asyncOp; rw [ev_some]; ev_cases G.ev a
@[local simp] private theorem thOf_none : (G.fail t r).thOf none = some t := rfl
@[local simp] private theorem thOf_some : (G.fail t r).thOf (some a) = G.thOf a := by
  unfold thOf; rw [ev_some]
  cases G.ev a with
  | unit i _ => simp only [Event.mapE, ev_some]; cases G.ev i <;> rfl
  | _ => rfl
@[local simp] private theorem ctaOf_none : (G.fail t r).ctaOf none = G.cta t := rfl
@[local simp] private theorem ctaOf_some : (G.fail t r).ctaOf (some a) = G.ctaOf a := by
  unfold ctaOf; rw [thOf_some, ev_some]; cases G.ev a <;> cases G.thOf a <;> rfl
@[local simp] private theorem cluOf_some : (G.fail t r).cluOf (some a) = G.cluOf a := by simp only [cluOf, ctaOf_some]; rfl
@[local simp] private theorem originCta_some : (G.fail t r).originCta (some a) = G.originCta a := by
  unfold originCta; rw [ev_some]; cases G.ev a <;> simp [Event.mapE]
@[local simp] private theorem scope_none : (G.fail t r).scope? none = none := rfl
@[local simp] private theorem scope_some : (G.fail t r).scope? (some a) = G.scope? a := by
  unfold scope?; rw [ev_some, acc_some]; ev_acc G.ev a, G.acc? a
@[local simp] private theorem rel_none : (G.fail t r).rel none = false := rfl
@[local simp] private theorem rel_some : (G.fail t r).rel (some a) = G.rel a := by
  unfold rel; rw [ev_some, acc_some]; ev_acc G.ev a, G.acc? a
@[local simp] private theorem acq_none : (G.fail t r).acq none = false := rfl
@[local simp] private theorem acq_some : (G.fail t r).acq (some a) = G.acq a := by
  unfold acq; rw [ev_some, acc_some]; ev_acc G.ev a, G.acc? a
@[local simp] private theorem obj_none : (G.fail t r).obj none = false := rfl
@[local simp] private theorem obj_some : (G.fail t r).obj (some a) = G.obj a := by unfold obj; rw [acc_some]; cases G.acc? a <;> simp
@[local simp] private theorem blocks_none : (G.fail t r).blocks none = false := rfl
@[local simp] private theorem blocks_some : (G.fail t r).blocks (some a) = G.blocks a := by unfold blocks; rw [acc_some]; cases G.acc? a <;> simp
@[local simp] private theorem upd_none : (G.fail t r).upd? none = none := rfl
@[local simp] private theorem upd_some : (G.fail t r).upd? (some a) = G.upd? a := by unfold upd? acc?; rw [ev_some]; ev_cases G.ev a
@[local simp] private theorem operand_none : (G.fail t r).operand? none = none := rfl
@[local simp] private theorem operand_some : (G.fail t r).operand? (some a) = G.operand? a := by unfold operand?; rw [acc_some]; cases G.acc? a <;> simp
@[local simp] private theorem proxy_some : (G.fail t r).proxy (some a) = G.proxy a := by
  unfold proxy; rw [ev_some]
  cases G.ev a with
  | own t r k y => cases y with
    | acc a => rcases a with ⟨_, a⟩; cases a <;> rfl
    | _ => rfl
  | _ => simp [Event.mapE]
@[local simp] private theorem rv_some : (G.fail t r).rv (some a) = G.rv a := by unfold rv; rw [acc_some]; rcases G.acc? a with _ | ⟨_, o⟩ <;> [rfl; cases o <;> rfl]
@[local simp] private theorem wv_some : (G.fail t r).wv (some a) = G.wv a := by
  unfold wv; rw [ev_some, acc_some]
  cases G.ev a <;> rcases G.acc? a with _ | ⟨_, o⟩ <;> try rfl
  all_goals cases o <;> simp [Event.mapE, Op.mapR]
@[local simp] private theorem reads_none : ¬(G.fail t r).Reads none := by simp [Reads]
@[local simp] private theorem reads_some : (G.fail t r).Reads (some a) ↔ G.Reads a := by unfold Reads; rw [acc_some]; cases G.acc? a <;> simp
@[local simp] private theorem writes_none : ¬(G.fail t r).Writes none := by simp [Writes]
@[local simp] private theorem writes_some : (G.fail t r).Writes (some a) ↔ G.Writes a := by
  unfold Writes; rw [ev_some, acc_some]; ev_acc G.ev a, G.acc? a
@[local simp] private theorem tcgen05_none : (G.fail t r).tcgen05 none = false := rfl
@[local simp] private theorem tcgen05_some : (G.fail t r).tcgen05 (some a) = G.tcgen05 a := by unfold tcgen05; rw [ev_some]; ev_cases G.ev a
@[local simp] private theorem tcBefore_none : (G.fail t r).tcBeforeFence none = false := rfl
@[local simp] private theorem tcAfter_none : (G.fail t r).tcAfterFence none = false := rfl
@[local simp] private theorem tcAfter_some : (G.fail t r).tcAfterFence (some a) = G.tcAfterFence a := by unfold tcAfterFence; rw [ev_some]; ev_cases G.ev a
@[local simp] private theorem tcBefore_some : (G.fail t r).tcBeforeFence (some a) = G.tcBeforeFence a := by
  unfold tcBeforeFence; rw [issueOf_some, ev_some]
  congr 1
  · ev_cases G.ev a
  · cases G.issueOf a <;> simp

/-! ## Relations -/

/-- Record `r` comes after all of thread `t`'s, and no event waits for the thread's end. -/
structure Open (G : Exec I E) (t : I.Th) (r : I.Rec) : Prop where
  last : ¬G.ro r r ∧ ∀ e r' k x, G.ev e = .own t r' k x → ¬G.ro r r' ∧ r' ≠ r
  waited : ∀ w, ¬G.WaitsFor w t

@[local simp] private theorem in_some {l} : (G.fail t r).In (some a) l ↔ G.In a l := by simp [In]
@[local simp] private theorem in_none {l} : ¬(G.fail t r).In none l := by simp [In]
@[local simp] private theorem po_some : (G.fail t r).po (some a) (some b) ↔ G.po a b := by simp [po]; rfl
@[local simp] private theorem strong_none : (G.fail t r).strong none = false := rfl
@[local simp] private theorem strong_some : (G.fail t r).strong (some a) = G.strong a := by simp [strong]
@[local simp] private theorem allocator_none : (G.fail t r).allocator none = false := rfl
@[local simp] private theorem allocator_some : (G.fail t r).allocator (some a) = G.allocator a := by simp [allocator]
private theorem po_none (h : G.Open t r) : ¬(G.fail t r).po none y := by
  cases y with
  | none => simp [po, show (G.fail t r).ro = G.ro from rfl, h.last.1]
  | some b =>
    rintro ⟨_, _, _, _, _, _, _, h1, h2, h3⟩
    cases h1
    obtain ⟨n, e⟩ := h.last.2 _ _ _ _ (mapE_own.1 h2)
    exact h3.elim n fun h => e h.1.symm

private theorem scope_iff : (G.fail t r).ScopeIncludes (some a) (some b) ↔ G.ScopeIncludes a b := by
  unfold ScopeIncludes; rw [scope_some]
  rcases G.scope? a with _ | ⟨⟩ <;> simp [deviceOf, launchAt]
@[local simp] private theorem memOp_some : (G.fail t r).IsMemOp (some a) ↔ G.IsMemOp a := by simp [IsMemOp]
@[local simp] private theorem sameFp_some : (G.fail t r).SameFp (some a) (some b) ↔ G.SameFp a b := by simp [SameFp]
@[local simp] private theorem overlap_some : (G.fail t r).Overlap (some a) (some b) ↔ G.Overlap a b := by simp [Overlap]
@[local simp] private theorem sameThread_some : (G.fail t r).SameThread (some a) (some b) ↔ G.SameThread a b := by simp [SameThread]
@[local simp] private theorem ms_some : (G.fail t r).MorallyStrong (some a) (some b) ↔ G.MorallyStrong a b := by simp [MorallyStrong, scope_iff]
@[local simp] private theorem atomic_some : (G.fail t r).AtomicWith (some a) (some b) ↔ G.AtomicWith a b := by simp [AtomicWith]
@[local simp] private theorem isInit_some : (G.fail t r).IsInit (some a) ↔ G.IsInit a := by simp [IsInit]
@[local simp] private theorem scFence_some : (G.fail t r).ScFence (some a) ↔ G.ScFence a := by simp [ScFence]
@[local simp] private theorem scFence_none : ¬(G.fail t r).ScFence none := by simp [ScFence]

/-- The steps of `S` start in `m`'s image and are `R`'s where they end there. -/
private def Down {A B : Type} (m : B → A) (S : A → A → Prop) (R : B → B → Prop) : Prop :=
  ∀ x y, S x y → ∃ a, x = m a ∧ ∀ b, y = m b → R a b

private theorem Down.trans {A B : Type} {m : B → A} {S : A → A → Prop} {R : B → B → Prop} (h : Down m S R) :
    Down m (Relation.TransGen S) (Relation.TransGen R) := by
  intro x y p
  induction p with
  | single e => obtain ⟨a, rfl, k⟩ := h _ _ e; exact ⟨a, rfl, fun b e => .single (k b e)⟩
  | tail _ e ih =>
    obtain ⟨a, rfl, k⟩ := ih
    obtain ⟨c, rfl, k'⟩ := h _ _ e
    exact ⟨a, rfl, fun b e => (k c rfl).tail (k' b e)⟩

private theorem Down.irrefl {A B : Type} {m : B → A} {S : A → A → Prop} {R : B → B → Prop} (h : Down m S R) (hR : ∀ a, ¬R a a) (x) : ¬S x x := fun e => by
  obtain ⟨a, rfl, k⟩ := h _ _ e
  exact hR a (k a rfl)

private theorem Down.of {S : Option E → Option E → Prop} {R : E → E → Prop} (h : ∀ y, ¬S none y) (k : ∀ a b, S (some a) (some b) → R a b) : Down some S R
  | none, _, e => (h _ e).elim
  | some a, _, e => ⟨a, rfl, fun b h => k a b (h ▸ e)⟩

variable (h : G.Open t r)

private theorem waitsFor {u} (hw : (G.fail t r).WaitsFor x u) : ∃ a, x = some a ∧ G.WaitsFor a u := by
  obtain ⟨t', ht, hw⟩ := hw
  cases x with
  | none => simp [IsStart] at hw
  | some a => exact ⟨a, rfl, t', by simpa using ht, by simpa [IsStart, Prereq, InFlight, launchOf] using hw⟩

private theorem commits {bulk k} : ∀ {a}, (G.fail t r).CommitsBetween bulk (some a) (some b) k → G.CommitsBetween bulk a b k := by
  induction k with
  | zero => simp [CommitsBetween]
  | succ k ih =>
    simp only [CommitsBetween, Option.exists, IsCommitGroup, ev_none, ev_some, mapE_own, po_some]
    rintro a (⟨-, ⟨_, _, _, h⟩, -⟩ | ⟨c, h, hc, hn⟩)
    · cases h
    · exact ⟨c, h, hc, ih hn⟩

private theorem tracked {j c} (k : (G.fail t r).TrackedByArm (some a) (some j) c (some b)) : G.TrackedByArm a j c b := by
  unfold TrackedByArm at k ⊢
  rw [ev_some] at k
  cases hb : G.ev b with
  | init => simp [hb, Event.mapE] at k
  | unit => simpa [hb, Event.mapE] using k
  | own _ _ _ e =>
    rw [hb] at k
    cases e with
    | asyncWait d => cases d with
      | group | groupRead => simp only [Event.mapE, proxy_some, operand_some] at k ⊢; exact k.imp_right (by first | exact commits | exact And.imp_left commits)
      | tc => simpa [Event.mapE] using k
      | _ => exact k
    | _ => exact k

private theorem completed : Down some (G.fail t r).CompletedBy G.CompletedBy := .of (by simp [CompletedBy, SameUnit, Issued]) fun a b ⟨o, k⟩ => by
  refine ⟨by simpa using o, k.imp (by simp [SameUnit]) ?_⟩
  simp only [Option.exists, Issued, issueOf_some, asyncOp_none, asyncOp_some]
  rintro (⟨_, ⟨-, k⟩, -⟩ | ⟨j, c, ⟨k, k'⟩, m⟩)
  · cases k
  · exact ⟨j, c, ⟨by simpa using k, k'⟩, tracked m⟩

@[local simp] private theorem readsFrom_none {a : Option E} : ¬(G.fail t r).ReadsFrom a none := by simp [ReadsFrom]
@[local simp] private theorem readsFrom_of_none {a : Option E} : ¬(G.fail t r).ReadsFrom none a := by simp [ReadsFrom]
@[local simp] private theorem readsFrom_some : (G.fail t r).ReadsFrom (some a) (some b) ↔ G.ReadsFrom a b := by simp [ReadsFrom, In]

private theorem obs : Down some (G.fail t r).Obs G.Obs := by
  have hop : Down some (G.fail t r).Hop G.Hop := .of (by simp [Hop]) (by simp [Hop])
  have hop' : Down some (fun a b => (G.fail t r).ReadsFrom a b ∧ (G.fail t r).AtomicWith a b) (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) :=
    .of (by simp) (by simp)
  rintro x y (k | ⟨k, m⟩)
  · obtain ⟨a, rfl, k'⟩ := hop.trans _ _ k; exact ⟨a, rfl, fun b e => .inl (k' b e)⟩
  · obtain ⟨a, rfl, k'⟩ := hop'.trans _ _ k; exact ⟨a, rfl, fun b e => .inr ⟨k' b e, by subst e; simpa using m⟩⟩

include h

private theorem afterGrid : Down some (G.fail t r).AfterGrid G.AfterGrid := by
  rintro x y ⟨u, hu, hw⟩
  obtain ⟨b, rfl, hw'⟩ := waitsFor hw
  cases x with
  | none => cases hu; exact (h.waited _ hw').elim
  | some a => exact ⟨a, rfl, fun _ e => by cases e; exact ⟨u, by simpa using hu, hw'⟩⟩

private theorem isWait (k : (G.fail t r).IsWait (some a)) : G.IsWait a := by
  refine k.imp (by simp) ?_
  rintro ⟨x, k | k⟩
  · obtain ⟨x, -, k⟩ := completed _ _ k; exact ⟨x, .inl (k a rfl)⟩
  · obtain ⟨x, -, k⟩ := afterGrid h _ _ k; exact ⟨x, .inr (k a rfl)⟩

private theorem enables : Down some (G.fail t r).Enables G.Enables := .of
  (fun y => by
    rintro (⟨-, p, -⟩ | i | ⟨c, -⟩ | g)
    · exact po_none h p
    · cases y <;> simp at i
    · obtain ⟨_, k, -⟩ := completed _ _ c; cases k
    · obtain ⟨_, k, -⟩ := afterGrid h _ _ g; cases k)
  fun a b => by
    rintro (⟨w, p, k⟩ | i | ⟨c, k⟩ | g)
    · exact .inl ⟨isWait h w, by simpa using p, by simpa [Effect, IsExit, WriteOnly] using k⟩
    · exact .inr (.inl (by simpa using i))
    · obtain ⟨_, e, c⟩ := completed _ _ c; cases e; exact .inr (.inr (.inl ⟨c b rfl, by simpa using k⟩))
    · obtain ⟨_, e, g⟩ := afterGrid h _ _ g; cases e; exact .inr (.inr (.inr (g b rfl)))

private theorem before : Down some (G.fail t r).Before G.Before := .trans <| .of
  (fun y k => k.elim (fun k => by obtain ⟨_, k, -⟩ := enables h _ _ k; cases k) (by simp [Dep, SameUnit]))
  fun a b => Or.imp (fun k => by obtain ⟨_, e, k⟩ := enables h _ _ k; cases e; exact k b rfl) (by simp [Dep, SameUnit])

omit h

private theorem relPattern : Down some (G.fail t r).RelPattern G.RelPattern := .of (by simp [RelPattern]) (by simp [RelPattern])

@[local simp] private theorem heads_some : (G.fail t r).HeadsAcquire (some a) ↔ G.HeadsAcquire a := by
  unfold HeadsAcquire; rw [acc_some]; cases G.acc? a <;> simp

private theorem acqPattern : Down some (G.fail t r).AcqPattern G.AcqPattern :=
  .of (by simp [AcqPattern, HeadsAcquire]) (by simp [AcqPattern])

private theorem sync : Down some (G.fail t r).Sync G.Sync := .of
  (by rintro y ⟨k | ⟨_, _, k, -⟩, -⟩ <;> [simp at k; (obtain ⟨_, k, -⟩ := relPattern _ _ k; cases k)])
  fun a b ⟨k, m, n⟩ => ⟨k.imp (by simp) fun ⟨w, r, p, o, q⟩ => by
    obtain ⟨w, rfl, o'⟩ := obs _ _ o
    obtain ⟨r, rfl, q'⟩ := acqPattern _ _ q
    obtain ⟨_, e, p'⟩ := relPattern _ _ p; cases e
    exact ⟨w, r, p' w rfl, o' r rfl, q' b rfl⟩, by simpa using m, by simpa using n⟩

@[local simp] private theorem isMbarInit_some : (G.fail t r).IsMbarInit (some a) ↔ G.IsMbarInit a := by simp [IsMbarInit]

@[local simp] private theorem restricts_some : (G.fail t r).Restricts (some a) (some b) ↔ G.Restricts a b := by
  unfold Restricts; rw [ev_some]
  rcases G.ev a with _ | ⟨_, _, _, x⟩ | _ <;> try rfl
  cases x <;> try rfl
  rename_i fn; cases fn <;> try rfl
  rename_i c; cases c <;> simp [Event.mapE]

private theorem tcSync : Down some (G.fail t r).TcSync G.TcSync := .of (by simp [TcSync]) fun a b ⟨k, k', w, r, p, o, q, p'⟩ => by
  obtain ⟨w, rfl, o'⟩ := obs _ _ o
  obtain _ | r := r
  · simp at q
  exact ⟨by simpa using k, by simpa using k', w, r, by simpa using p, o' r rfl, by simpa using q, by simpa using p'⟩

private theorem pipe : Down some (G.fail t r).Pipe G.Pipe := .of (by simp [Pipe, Issued]) (by simp [Pipe, Issued])

private theorem joins : Down some (G.fail t r).Joins G.Joins := .of (by simp [Joins]) fun a b => by simp [Joins, Hop]

include h

private theorem starts : Down some (G.fail t r).Starts G.Starts := by
  rintro x y (⟨k, k'⟩ | ⟨a, b, c, d, g, _, _, p, q, m⟩)
  · obtain ⟨a, rfl, l⟩ := afterGrid h _ _ k
    exact ⟨a, rfl, fun b e => .inl ⟨l b e, by subst e; simpa [IsStart] using k'⟩⟩
  · obtain _ | x := x
    · exact (po_none h p).elim
    obtain _ | g := g
    · simp [Triggers] at q
    refine ⟨x, rfl, fun y e => .inr ?_⟩
    subst e
    exact ⟨by simpa using a, by simpa using b, scope_iff.1 c, by simpa [IsStart] using d, g, _, _, by simpa using p,
      by simpa [Triggers] using q, by simpa using m.1, by simpa using m.2.1, m.2.2⟩

private theorem carries_none {z} : ¬(G.fail t r).Carries z none y := by
    rintro (⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | k | ⟨k, -⟩ | k)
    · exact po_none h k
    · obtain ⟨_, k, -⟩ := sync _ _ k; cases k
    · obtain ⟨_, k, -⟩ := tcSync _ _ k; cases k
    · obtain ⟨_, k, -⟩ := pipe _ _ k; cases k
    · cases y <;> simp at k
    · obtain ⟨_, k, -⟩ := starts h _ _ k; cases k

private theorem carries {z} : Down some ((G.fail t r).Carries (some z)) (G.Carries z) := .of (fun _ => carries_none h) fun a b => by
  rintro (k | ⟨k, k'⟩ | ⟨k, k'⟩ | k | k | k)
  · exact .inl (by simpa [CausalPo] using k)
  · obtain ⟨_, e, k⟩ := sync _ _ k; cases e; exact .inr (.inl ⟨k b rfl, by simpa using k'⟩)
  · obtain ⟨_, e, k⟩ := tcSync _ _ k; cases e; exact .inr (.inr (.inl ⟨k b rfl, by simpa using k'⟩))
  · obtain ⟨_, e, k⟩ := pipe _ _ k; cases e; exact .inr (.inr (.inr (.inl (k b rfl))))
  · exact .inr (.inr (.inr (.inr (.inl (by simpa using k)))))
  · obtain ⟨_, e, k⟩ := starts h _ _ k; cases e; exact .inr (.inr (.inr (.inr (.inr (k b rfl)))))

private theorem along_none {z} (k : (G.fail t r).Along z none y) : y = none := by
  rcases Relation.ReflTransGen.cases_head k with k | ⟨_, k, -⟩
  · exact k.symm
  · exact (carries_none h k).elim

private theorem along {z} (k : (G.fail t r).Along (some z) (some a) (some b)) : G.Along z a b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 k with e | k
  · cases e; exact .refl
  · obtain ⟨_, e, k'⟩ := (carries h).trans _ _ k; cases e; exact (k' b rfl).to_reflTransGen

private theorem aloneBefore : Down some (G.fail t r).AloneBefore G.AloneBefore := by
  rintro x y (k | k | ⟨k, p⟩ | k)
  · obtain ⟨a, rfl, k'⟩ := completed _ _ k; exact ⟨a, rfl, fun b e => .inl (k' b e)⟩
  · obtain ⟨a, rfl, k'⟩ := joins _ _ k; exact ⟨a, rfl, fun b e => .inr (.inl (k' b e))⟩
  · cases x with
    | none => simp at k
    | some a => exact ⟨a, rfl, fun b e => by subst e; exact .inr (.inr (.inl ⟨by simpa using k, by simpa using p⟩))⟩
  · obtain ⟨a, rfl, k'⟩ := afterGrid h _ _ k; exact ⟨a, rfl, fun b e => .inr (.inr (.inr (k' b e)))⟩

private theorem baseCause_none (k : (G.fail t r).BaseCause none y) : y = none := by
  obtain ⟨_, _ | k, k'⟩ := k
  · exact along_none h k'
  · obtain ⟨_, e, -⟩ := aloneBefore h _ _ k; cases e

private theorem baseCause (k : (G.fail t r).BaseCause (some a) (some b)) : G.BaseCause a b := by
  obtain ⟨_ | c, k, k'⟩ := k
  · cases along_none h k'
  refine ⟨c, ?_, along h k'⟩
  rcases k with _ | k
  · exact .refl
  · obtain ⟨_, e, k'⟩ := aloneBefore h _ _ k; cases e; exact .single (k' c rfl)

private theorem across {f : Option E} (k : (G.fail t r).Across x y f (some b)) : ∃ c, f = some c := by
  cases f with
  | some c => exact ⟨c, rfl⟩
  | none =>
    rcases k with ⟨-, k⟩ | ⟨_, -, k, k'⟩
    · cases along_none h k
    · cases along_none h k; cases along_none h k'

private theorem across_some {c e : E} (k : (G.fail t r).Across (some a) (some b) (some c) (some e)) : G.Across a b c e := by
  rcases k with ⟨e, k⟩ | ⟨_ | d, e, k, k'⟩
  · exact .inl ⟨by simpa using e, along h k⟩
  · cases along_none h k'
  · exact .inr ⟨d, by simpa [IsStart] using e, along h k, along h k'⟩

private theorem proxyFence {f : Option E} (k : (G.fail t r).ProxyFence x f (some a)) : ∃ b c, x = some b ∧ f = some c ∧ G.ProxyFence b c a := by
  have own {x t' r' k' e} (hx : (G.fail t r).ev x = .own t' r' k' e) (n : e ≠ .fail) : ∃ a, x = some a ∧ G.ev a = .own t' r' k' e := by
    cases x with
    | none => cases hx; exact (n rfl).elim
    | some a => exact ⟨a, rfl, mapE_own.1 hx⟩
  obtain ⟨k', k⟩ := k
  split at k
  all_goals first | exact k.elim | skip
  all_goals
    next hx hf =>
      obtain ⟨b, rfl, hb⟩ := own hx nofun
      obtain ⟨c, rfl, hc⟩ := own hf nofun
      refine ⟨b, c, rfl, rfl, by simpa using k', ?_⟩
      rw [hb, hc]
      simpa [deviceOf, launchAt] using k

private theorem surfaces (k : (G.fail t r).Surfaces (some a) (some b)) : G.Surfaces a b := by
  rcases k with k | k | k | ⟨k, c, k'⟩
  · exact .inl (by simpa using k)
  · obtain ⟨_, _, e, e', k⟩ := proxyFence h k; cases e; cases e'; exact .inr (.inl k)
  · refine .inr (.inr (.inl ?_))
    rw [proxy_some] at k
    split at k <;> rename_i hp
    · obtain ⟨_, e, k⟩ := afterGrid h _ _ k; cases e; rw [ite_eq_left hp]; exact k b rfl
    · rw [ite_eq_right hp]; simpa [IsStart] using k
  · obtain ⟨_, e, c⟩ := completed _ _ c; cases e
    exact .inr (.inr (.inr ⟨by simpa [IsBulk] using k, c b rfl, by simpa using k'⟩))

private theorem proxyPreserved (k : (G.fail t r).ProxyPreserved x (some b)) : ∃ a, x = some a ∧ G.ProxyPreserved a b := by
  obtain ⟨n, k⟩ := k
  have : ∃ a, x = some a := by
    obtain _ | a := x
    · rcases k with ⟨k, -⟩ | ⟨f, k, -, k'⟩
      · cases baseCause_none h k
      · cases baseCause_none h k
        rcases k' with ⟨-, k⟩ | ⟨_, _, k, k', -⟩
        · obtain ⟨_, k⟩ := across h k; cases k
        · obtain ⟨_, _, rfl, -, -⟩ := proxyFence h k; obtain ⟨_, k⟩ := across h k'; cases k
    · exact ⟨a, rfl⟩
  obtain ⟨a, rfl⟩ := this
  refine ⟨a, rfl, by simpa using n, k.imp (fun k => ⟨baseCause h k.1, by simpa using k.2⟩) ?_⟩
  rintro ⟨f, k, k', ⟨p, q⟩ | ⟨q, g, p, c, l, l'⟩⟩
  · obtain ⟨f, rfl⟩ := across h q
    exact ⟨f, baseCause h k, surfaces h k', .inl ⟨by simpa using p, across_some h q⟩⟩
  · obtain ⟨q, g, rfl, rfl, p'⟩ := proxyFence h p
    obtain ⟨f, rfl⟩ := across h c
    exact ⟨f, baseCause h k, surfaces h k', .inr ⟨q, g, p', across_some h c, along h l, along h l'⟩⟩

private theorem cause (k : (G.fail t r).Cause (some a) (some b)) : G.Cause a b := by
  rcases k with k | ⟨z, o, k⟩ | ⟨p, w, g, k, l⟩ | ⟨i, o, j, e, k⟩
  · obtain ⟨_, e, k⟩ := proxyPreserved h k; cases e; exact .inl k
  · obtain ⟨z, rfl, k'⟩ := proxyPreserved h k
    obtain ⟨_, e, o'⟩ := obs _ _ o; cases e
    exact .inr (.inl ⟨z, o' z rfl, k'⟩)
  · obtain _ | w := w
    · cases along_none h k
    obtain ⟨_, e, g⟩ := afterGrid h _ _ g; cases e
    exact .inr (.inr (.inl ⟨by simpa using p, w, g w rfl, along h k, by simpa [launchAt] using l⟩))
  · obtain ⟨j, e', rfl⟩ := Option.map_eq_some_iff.1 (issueOf_some ▸ e)
    exact .inr (.inr (.inr ⟨by simpa using i, by simpa using o, j, e', baseCause h k⟩))

/-- **A failure at a thread's end leaves an admitted execution admitted.** -/
theorem Admitted.fail (ha : G.Admitted) : (G.fail t r).Admitted where
  wf := {
    rf_wf := fun w l r k => by cases w <;> cases r <;> simp at k ⊢; exact ha.wf.rf_wf _ _ _ k
    rf_total := fun r l k i => by
      cases r <;> simp at k i ⊢
      exact ha.wf.rf_total _ _ k i
    rf_unique := fun w w' l r k k' => by
      cases w <;> cases w' <;> cases r <;> simp at k k' ⊢
      exact ha.wf.rf_unique _ _ _ _ k k'
    rv_wf := fun r k => by
      cases r <;> simp at k ⊢
      simpa [Returns] using ha.wf.rv_wf _ k
    co_wf := fun a b k => by cases a <;> cases b <;> simp at k ⊢; exact ha.wf.co_wf _ _ k
    co_irrefl := fun a => by cases a <;> simp; exact ha.wf.co_irrefl _
    co_trans := fun a b c k k' o => by
      cases a <;> cases b <;> cases c <;> simp at k k' o ⊢
      exact ha.wf.co_trans _ _ _ k k' o
    co_total := fun a b k k' o n => by
      cases a <;> cases b <;> simp at k k' o n ⊢
      exact ha.wf.co_total _ _ k k' o n
    co_init := fun a b i k o n => by
      cases a <;> cases b <;> simp at i k o n ⊢
      · simp [IsInit] at i
      · exact ha.wf.co_init _ _ i k o n
    sc_wf := fun a b k => by cases a <;> cases b <;> simp at k ⊢; exact ha.wf.sc_wf _ _ k
    sc_total := fun a b k k' o n => by
      cases a <;> cases b <;> simp at k k' o n ⊢
      exact ha.wf.sc_total _ _ k k' o n }
  noThinAir := (before h).irrefl ha.noThinAir
  waitsSatisfied
    | none, _, k, _ => by simp at k
    | some a, o, k, b => by
      obtain ⟨o, k', rfl⟩ := Option.map_eq_some_iff.1 (acc_some ▸ k)
      simpa using ha.waitsSatisfied a o k' (by simpa using b)
  gridsEnded := by
    refine ⟨fun w u k => ?_, fun w u u' k q f => ?_⟩
    · obtain ⟨_, -, k⟩ := waitsFor k
      obtain ⟨e, -, k⟩ := ha.gridsEnded.1 _ _ k
      exact ⟨some e, trivial, by simpa using k⟩
    · obtain _ | w := w
      · simp [IsStart] at k
      refine (ha.gridsEnded.2 w u u' (by simpa [IsStart] using k) (by simpa using q) f).imp ?_ (.imp ?_ ?_)
      · exact fun ⟨e, _, q, c⟩ => ⟨some e, trivial, by simpa [Triggers] using q, by simpa using c⟩
      · exact fun ⟨e, _, k⟩ => ⟨some e, trivial, by simpa using k⟩
      · rintro no (_ | e) _ q
        · simp [Triggers] at q
        · simpa using no e trivial (by simpa [Triggers] using q)
  cohCause x y k c := by
    cases x <;> cases y <;> simp [Com] at k
    exact ha.cohCause _ _ k (cause h c)
  baseAcyclic := (Down.trans (.of (fun _ k => carries_none h (k none)) fun a b k z => by
    obtain ⟨_, e, k⟩ := carries h _ _ (k (some z)); cases e; exact k b rfl)).irrefl ha.baseAcyclic
  rmwAfterSource w l r k := by
    cases w <;> cases r <;> simp at k ⊢
    exact ha.rmwAfterSource _ _ _ k
  scPerLoc S hS x k := by
    let T : Set E := {a | some a ∈ S}
    have down : Down (fun a : T => (⟨some a.1, a.2⟩ : S)) (fun a b => (G.fail t r).po a b ∨ (G.fail t r).Com a b) fun a b => G.po a b ∨ G.Com a b := by
      rintro ⟨_ | a, m⟩ y k
      · exact (k.elim (po_none h) (by simp [Com])).elim
      · exact ⟨⟨a, m⟩, rfl, by rintro b rfl; simpa [Com] using k⟩
    exact down.trans.irrefl (ha.scPerLoc T fun a b => atomic_some.1 (hS ⟨_, a.2⟩ ⟨_, b.2⟩)) x k

end Lachesis.Exec
