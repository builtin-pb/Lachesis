import Kernels.DeepSeekRouter.Sync.Access
import Kernels.DeepSeekRouter.Sync.RoundCount
import Kernels.DeepSeekRouter.Sync.BarFirst

/-! # Defined operations on every issued prefix

A data update cannot perpetuate an object's value. Induct along
reads-from between issued thread events, strictly ordered by No Thin
Air. Initialization can supply leftover data, but no object at a byte.
The three kinds of synchronization have their own state invariants. -/

namespace Lachesis.Router.History
open Front Exec Realizable

variable {S : Launches} {gate : Gate} {left right : Launched}
    {H : History gate S left right} {e : H.E}

theorem initial_plain {o v} (tag : Byte v)
    (init : H.X.IsInit e) (hit : H.X.In e (o,v)) : (H.X.wv e).obj = false := by
  obtain ⟨p,tag⟩ := tag
  obtain ⟨l,w,ev⟩ := init
  rw [In,fp,ev,List.mem_singleton] at hit
  subst l
  rw [wv,ev,H.graph.initial_value ev]
  cases o with
  | none =>
    cases v <;> simp only [Loc.ByteAt] at tag
    · rfl
    · simp only [Launches.prog]
      split <;> rfl
  | some k =>
    change (S.launches[k]?.elim .leftover fun g => g.ℓ.init g.d v).obj = false
    cases S.launches[k]? with
    | none => rfl
    | some g =>
      cases v with
      | byte _ c _ =>
        cases c <;> simp only [Option.elim,KLaunch.init,Loc.init]
        all_goals repeat' split
        all_goals rfl
      | heap => simp only [Option.elim,KLaunch.init,Loc.init]; split <;> rfl
      | _ => cases tag

structure Sound (H : History gate S left right) (e : H.E) : Prop where
  defined : ∀ op ∈ H.X.acc? e, op.2.defined
  phase : ¬H.X.mbUpdate e
  free : H.X.Writes e → (H.X.wv e).owed = false
  plain : ∀ {o v}, Byte v →
    H.X.In e (o,v) → ∃ n, H.X.wv e = .num n

namespace Sound

private theorem numeric {p} {a : Op H.E p} (op : H.X.acc? e = some ⟨p,a⟩)
    (defined : a.defined) (phase : ¬H.X.mbUpdate e) (num : ∃ n, H.X.wv e = .num n) :
    H.Sound e := by
  obtain ⟨n,h⟩ := num
  refine ⟨?_,phase,fun _ => by rw [h]; rfl,fun _ _ => ⟨_,h⟩⟩
  intro b mem
  simp only [Option.mem_def,op,Option.some.injEq] at mem
  subst b
  exact defined

theorem data {t : S.Thread} {i k : Nat} {a : Access Location Empty .thread}
    (ev : H.X.ev e = .own t (t,i) k (.acc a)) (h : PrivatePlace.DataOp a.op)
    (value : H.X.Reads e → ∃ n, H.X.rv e = .num n) : H.Sound e := by
  obtain ⟨p,op⟩ := a
  change PrivatePlace.DataOp op at h
  cases op <;> try exact h.elim
  case read s v u =>
    cases s <;> cases u <;> try exact h.elim
    obtain ⟨n,hn⟩ := value (by rw [Exec.Reads,acc?,ev]; rfl)
    simp [rv,acc?,ev] at hn
    subst v
    exact numeric (by rw [acc?,ev]) rfl (by simp [mbUpdate,upd?,acc?,ev])
      ⟨0,by simp [wv,acc?,ev]⟩
  case write s n =>
    exact numeric (by rw [acc?,ev]) rfl (by simp [mbUpdate,upd?,acc?,ev])
      ⟨n,by simp [wv,acc?,ev]⟩
  case rmw s u v b =>
    cases u <;> try exact h.elim
    obtain ⟨n,hn⟩ := value (by rw [Exec.Reads,acc?,ev]; rfl)
    simp [rv,acc?,ev] at hn
    subst v
    exact numeric (by rw [acc?,ev]) rfl (by simp [mbUpdate,upd?,acc?,ev])
      (by simp [wv,ev,acc?,Upd.eval])

theorem cta (t : S.Thread) (hit : H.X.In e ((S.prog.env t).bar 0))
    (no : ¬H.X.IsInit e) : H.Sound e := by
  let lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone ((S.prog.env t).bar 0) := by
    rw [bar]; infer_instance
  have hw := H.barWord t
  obtain ⟨hr,_,fp⟩ := H.sync_access t hit no
  obtain ⟨_,_,_,_,h⟩ := H.bar_events t hit no
  constructor
  · intro op mem
    obtain ⟨s,val,ok⟩ := hw.rv_bar H.ok hr hit
    rcases h with ⟨v,ev⟩|⟨p,v,ev⟩
    · simp [acc?,ev,rv] at mem val
      subst op
      simp [Op.defined,val,Upd.eval,BarState.arrive,ok]
    · simp [acc?,ev,rv] at mem val
      subst op
      simp [Op.defined,val,Cond.eval]
  · rcases h with ⟨_,ev⟩|⟨_,_,ev⟩ <;> simp [mbUpdate,upd?,acc?,ev]
  · intro write
    obtain ⟨s,val,_⟩ := hw.wv_bar H.ok write hit
    rw [val]; rfl
  · intro o v tag hv
    rw [In,fp,List.mem_singleton,bar] at hv
    cases hv
    obtain ⟨_,tag⟩ := tag
    cases tag

theorem counted {l : Location} [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l]
    (hw : H.X.Counted l) (hit : H.X.In e l) (other : ¬ Byte l.2)
    (no : ¬H.X.IsInit e) : H.Sound e := by
  refine ⟨fun _ => hw.defined H.graph H.ok hit,?_,fun write => hw.owed H.graph H.ok write hit,?_⟩
  · rcases hw.acc e hit no with ⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩ <;>
      simp [mbUpdate,upd?,acc?,ev]
  intro o v tag hv
  cases hw.one hit hv
  exact (other tag).elim

end Sound

theorem sound (H : History gate S left right) {e : H.E}
    (mem : H.X.IsMemOp e) (no : ¬H.X.IsInit e) : H.Sound e := by
  classical
  let all := (H.graph.finite_own (Q := H.X.IsThread) (fun _ h => h)).toFinset
  let rank (e : H.E) := (all.filter (H.X.Before · e)).card
  have earlier {e w l} (hw : ¬H.X.IsInit w) (rf : H.X.rf w l e) : rank w < rank e := by
    obtain ⟨wr,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    obtain ⟨_,_,_,_,ev⟩ := H.writer hw wr
    have wm : w ∈ all := by
      simp only [all,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
      exact ⟨_,_,_,_,ev⟩
    have lt : H.X.Before w e := .single (.inr (.inr ⟨l,rf⟩))
    apply Finset.card_lt_card
    constructor
    · intro a ha
      obtain ⟨a1,a2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨a1,a2.trans lt⟩
    intro h
    exact H.ok.noThinAir w (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨wm,lt⟩))).2
  suffices go : ∀ n, ∀ e, rank e = n → H.X.IsMemOp e → ¬H.X.IsInit e → H.Sound e from
    go _ _ rfl mem no
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e eq mem no
    cases H.access_case no mem with
    | data ev op place =>
      apply Sound.data ev op
      intro read
      apply (H.ok.wf.rv_wf e read).number
      intro w l rf
      obtain ⟨wr,_,hit,at_⟩ := H.ok.wf.rf_wf w l e rf
      obtain ⟨x,v⟩ := l
      by_cases init : H.X.IsInit w
      · exact initial_plain (place at_).1 init hit
      obtain ⟨_,num⟩ := (ih _ ((earlier init rf).trans_eq eq) w rfl (.inr wr) init).plain (place at_).1 hit
      rw [num]; rfl
    | bar t hit => exact Sound.cta t hit no
    | warp κ c w μ m hit =>
      exact Sound.counted (H.counted κ c w μ m) hit (by rintro ⟨_,tag⟩; cases tag) no
    | round κ c d hit =>
      exact Sound.counted (H.round_counted κ c d) hit (by rintro ⟨_,tag⟩; cases tag) no

end Lachesis.Router.History
