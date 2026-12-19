import Proofs.Kit.Flow.Tape

/-!
# What a symbolic path proves of a thread

At every reached instruction we get its actual PC and the values of the operands retained by its port. In particular we get them at the first instruction still to run, before assuming that it has a valid step. A continuation depends only on the returned registers of successful instructions. It can therefore be checked before proving that all the meetings in a run succeeded.
-/

namespace Lachesis.Flow

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {s : State}
  {cfg : Config} {p : Path} {pc fuel stop cursor : Nat} {b : Bank} {ρ : Valuation}

structure Effect where
  tag : Tag
  args : List Nat
  deriving DecidableEq, Repr

def Call.eval (ρ : Valuation) (c : Call) : Effect := ⟨c.tag,c.args.map (Term.eval ρ)⟩

def Matches (e : Env Nat L) (s : State) (i : Instr Nat) (c : Effect) (ds : List Nat) : Prop :=
  ∃ args data, port i = some ⟨c.tag,args,data,ds⟩ ∧ args.mapM (s.val e) = some c.args ∧ (data.mapM (s.val e)).isSome

def Seen (e : Env Nat L) (s : State) : Option Effect → Prop
  | none =>
    (∃ r s', Valid e s r s') ∧ ∀ r s', Valid e s r s' → r = ⟨[],[]⟩
  | some c => ∃ i ds, Fired e s i ∧ Matches e s i c ds

namespace Tape

variable (x : Tape e rs) {base i j : Nat}

/-- A run is known up to and including its last state. Only an instruction that has already faulted may stop the traversal early. -/
def Live (i : Nat) : Prop := i ≤ rs.length ∧ (x.st i).fault = false

theorem live_of_lt (hi : i < rs.length) : x.Live i := ⟨hi.le,x.fault_free hi⟩

theorem Live.earlier {x : Tape e rs} (h : x.Live j) (hi : i ≤ j) : x.Live i := by
  rcases hi.eq_or_lt with rfl | hlt
  · exact h
  exact x.live_of_lt (lt_of_lt_of_le hlt h.1)

/-- The client's only proof about effects needed to follow a path. -/
def Replies (base : Nat) (cfg : Config) (ρ : Valuation) (log : Log) : Prop :=
  ∀ ⦃i z c ds vs cursor⦄, ((x.st i).pc, some c) ∈ log → x.First base i →
    Fired e (x.st i) z → AtCall e (x.st i) z ρ c ds → cfg.reply (x.st i).pc cursor c = some vs →
    x.Live (i+1) →
      (x.st (i+1)).pc = nextPC e.code.length (x.st i).pc c.tag ∧ Results ρ (x.st i) (x.st (i+1)) ds vs

/-- The path covers a segment of the run and determines its endpoint whenever that endpoint is live. -/
structure Follows (i : Nat) (ρ : Valuation) (p : Path) : Prop where
  atPC : ∀ ⦃j pc c⦄, p.log[j]? = some (pc,c) → x.Live (i+j) →
    (x.st (i+j)).pc = pc ∧ Seen e (x.st (i+j)) (c.map (Call.eval ρ))
  finish : x.Live (i+p.log.length) →
    (x.st (i+p.log.length)).pc = p.next ∧ Holds ρ p.bank (x.st (i+p.log.length))

theorem follows (hw : cfg.window = e.window) (hs : Sound ρ cfg.reduce)
    (hb : x.Live i → x.First base i ∧ (x.st i).pc = pc ∧ Holds ρ b (x.st i))
    (hc : ∀ pc a, cfg.choose pc = some a → a = x.choice base pc)
    (h : walk cfg e.code.toArray stop fuel pc b cursor = some p)
    (hr : x.Replies base cfg ρ p.log) : x.Follows i ρ p := by
  induction fuel generalizing pc b i p cursor with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨k',⟨g,z⟩,m,hk,hcode,hm,hl⟩ := walk_cases h
    have heq : k = k' := Nat.succ.inj hk
    subst k'
    simp only [List.size_toArray] at hm
    simp only [List.getElem?_toArray] at hcode
    have hmem : (pc,m.call) ∈ p.log := by
      rcases hl with ⟨_,_,_,_,rfl⟩ | ⟨_,rfl⟩ <;> exact .head _
    have step (hi : x.Live i) :
        ((x.st i).pc = pc ∧ Seen e (x.st i) (m.call.map (Call.eval ρ))) ∧
        (x.Live (i+1) → (x.st (i+1)).pc = m.next ∧ Holds ρ m.bank (x.st (i+1))) := by
      obtain ⟨hfirst,hpc,hbank⟩ := hb hi
      rw [← hpc] at hcode hm hmem
      rcases move_ok hw hs hbank hi.2 hcode (x.directed hfirst hc) hm with
        ⟨hem,hcan,hall⟩ | ⟨c,ds,vs,hc',hfire,ha,hr',hnext,hbank'⟩
      · rw [hem]
        refine ⟨⟨hpc,hcan,fun r s hv => (hall r s hv).1⟩, ?_⟩
        intro hi'
        obtain ⟨-,hp,-,hb'⟩ := hall _ _ (x.step (List.getElem?_eq_getElem hi'.1))
        exact ⟨hp,hb'⟩
      · rw [hc'] at hmem ⊢
        refine ⟨⟨hpc,z,ds,hfire,ha⟩,?_⟩
        intro hi'
        obtain ⟨hpc',hres⟩ := hr hmem hfirst hfire ha hr' hi'
        rw [hnext,hbank']
        exact ⟨hpc',hres _ hbank⟩
    rcases hl with ⟨ha,_,r,hrun,rfl⟩ | ⟨_,rfl⟩
    · have hf : x.Follows (i+1) ρ r := by
        apply ih (b := m.bank) (pc := m.next) _ hrun
        · exact fun _ _ _ _ _ _ hmem => hr (List.mem_cons_of_mem _ hmem)
        intro hi'
        have hi := hi'.earlier (Nat.le_succ i)
        obtain ⟨hpc,hreg⟩ := (step hi).2 hi'
        exact ⟨(hb hi).1.next (by rw [(hb hi).2.1,hpc]; exact ha), hpc,hreg⟩
      constructor
      · rintro (_|j) q c hj hi
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hj)
          exact (step hi).1
        · rw [show i + (j+1) = i+1+j by omega] at hi ⊢
          exact hf.atPC hj hi
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 r.log.length] using hf.finish
    · constructor
      · rintro (_|j) q c hj hi
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hj)
          exact (step hi).1
        · simp at hj
      · exact fun hi => (step (hi.earlier (Nat.le_succ i))).2 hi

end Tape

theorem walk_order {code : Array Line} (h : walk cfg code stop fuel pc b cursor = some p) :
    p.log.Pairwise (fun x y => x.1 < y.1) ∧
    (∀ y ∈ p.log, pc ≤ y.1 ∧ y.1 < code.size) ∧ p.log ≠ [] := by
  induction fuel generalizing pc b p cursor with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨k',line,m,hk,hcode,_,hl⟩ := walk_cases h
    have hlt : pc < code.size := (Array.getElem?_eq_some_iff.mp hcode).choose
    have heq : k = k' := Nat.succ.inj hk
    subst k'
    rcases hl with ⟨ha,_,r,hr,rfl⟩ | ⟨_,rfl⟩
    · obtain ⟨hp,hm,-⟩ := ih hr
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => lt_of_lt_of_le ha (hm y hy).1, hp⟩,?_,by simp⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨le_rfl,hlt⟩
      · exact ⟨ha.le.trans (hm y hy).1,(hm y hy).2⟩
    · simp [hlt]

end Lachesis.Flow
