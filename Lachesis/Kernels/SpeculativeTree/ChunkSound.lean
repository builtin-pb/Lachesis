import Kernels.SpeculativeTree.ChunkPrivateSafe

/-! # Every data operation and every synchronization operation is defined

The fed invariant provides numeric replies. Warp meetings count
the offers and CTA barriers consume a well-formed state even at
the end of an unfinished call. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec

variable {S : Launches} {jobs : Nat} {calls : Nat → Batch} {H : History S programs jobs calls} {e : H.E}
def dataByte (v : Loc) : Bool := v matches Loc.heap .. | Loc.byte ..

structure Sound (H : History S programs jobs calls) (e : H.E) : Prop where
  defined : ∀ op ∈ H.X.acc? e, op.2.defined
  phase : ¬H.X.mbUpdate e
  free : H.X.Writes e → (H.X.wv e).owed = false
  plain : ∀ {o v}, dataByte v →
    H.X.In e (o,v) → (H.X.wv e).obj = false

namespace Sound

private theorem numeric {p} {a : Op H.E p} (op : H.X.acc? e = some ⟨p,a⟩)
    (defined : a.defined) (phase : ¬H.X.mbUpdate e) (num : ∃ n, H.X.wv e = .num n) :
    H.Sound e := by
  obtain ⟨n,h⟩ := num
  refine ⟨?_,phase,fun _ => by rw [h]; rfl,fun _ _ => by rw [h]; rfl⟩
  intro b mem
  simp only [Option.mem_def,op,Option.some.injEq] at mem
  subst b
  exact defined

theorem data (fed : H.X.Fed) (no : ¬H.X.IsInit e) {p} {a : Op H.E p}
    (op : H.X.acc? e = some ⟨p,a⟩) (h : Private.Plain a) : H.Sound e := by
  have value (read : a.reads) (plain : a.obj = false) : ∃ n, H.X.rv e = .num n :=
    fed.value H.ok (by rw [Exec.Reads,op]; exact read) (by rw [obj,op]; exact plain)
  cases a with
  | read s u v =>
    have plain : (Op.read (R:=H.E) s u v).obj = false := by
      cases u with
      | test c | wait c => exact h.1
      | _ => rfl
    obtain ⟨n,hn⟩ := value rfl plain
    simp only [rv,op,Option.bind_some,Op.rv?,Option.getD_some] at hn
    subst v
    apply numeric op
    · cases u with
      | test c | wait c => exact h.2 n
      | _ => rfl
    · simp [mbUpdate,upd?,op]
    · cases ev : H.X.ev e with
      | init => exact (no ⟨_,_,ev⟩).elim
      | _ => exact ⟨0,by rw [wv,ev,op]⟩
  | write s n =>
    apply numeric op rfl (by simp [mbUpdate,upd?,op])
    cases ev : H.X.ev e with
    | init => exact (no ⟨_,_,ev⟩).elim
    | _ => exact ⟨n,by rw [wv,ev,op]⟩
  | rmw s u b v =>
    cases u <;> try exact h.elim
    obtain ⟨n,hn⟩ := value rfl rfl
    simp only [rv,op,Option.bind_some,Op.rv?,Option.getD_some] at hn
    subst v
    apply numeric op rfl (by simp [mbUpdate,upd?,op])
    cases ev : H.X.ev e with
    | init => exact (no ⟨_,_,ev⟩).elim
    | _ => simp [wv,ev,op,Upd.eval]
  | _ => exact h.elim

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
    contradiction

theorem warp {κ : Fin S.launches.length} {c w μ n} (hit : H.X.In e (some κ.val,.meet c w μ n))
    (no : ¬H.X.IsInit e) : H.Sound e := by
  have hw := H.counted κ c w μ n
  refine ⟨fun _ => hw.defined H.graph H.ok hit,?_,fun write => hw.owed H.graph H.ok write hit,?_⟩
  · rcases hw.acc e hit no with ⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩ <;>
      simp [mbUpdate,upd?,acc?,ev]
  intro o v tag hv
  cases hw.one hit hv
  contradiction

end Sound

private theorem map_plain (a : Op Empty .thread) :
    Private.Plain a → Private.Plain (a.mapR (Empty.elim : Empty → H.E)) := by
  cases a with
  | read _ u _ => cases u <;> exact id
  | rmw _ u _ _ => cases u <;> exact id
  | _ => exact id

theorem sound (H : History S programs jobs calls) {e : H.E} (fed : H.X.Fed)
    (mem : H.X.IsMemOp e) (no : ¬H.X.IsInit e) : H.Sound e := by
  obtain ⟨t,i,k,a,ev,kind⟩ := H.shape no mem
  rcases kind with ⟨plain,_⟩|sync|⟨μ,m,meet⟩
  · exact Sound.data fed no (by rw [acc?,ev]) (map_plain (H := H) a.op plain)
  · apply Sound.cta t _ no
    simp [In,fp_own ev,Ev.fp,sync,bar,Launches.byte_own]
  · apply Sound.warp (κ := t.1) (c := t.2.1.val) (w := t.2.2.val/32) (μ := μ) (n := m) _ no
    simp [In,fp_own ev,Ev.fp,meet,History.meet,Launches.byte_own]

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.sound
