import Kernels.GemmFp4.Traffic
import Kernels.GemmFp4.Probe

/-! # All operations see their word's initialization -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc} {runs : Thread ℓ → List (StepOut Loc)}
  {w : Word} {t : Thread ℓ} {p : Spot} {c : Slot} {i : Nat} {e : E}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t


variable {n : Nat} {x : Seat}
/-- A unit's payment is a load's, or a commit's of the first CTA's MMA warp, which has passed its first fence. -/
theorem Pays.unit {k j : Nat} (due : x ∈ due w) (pay : Pays ℓ w n x t p (.unit k j)) :
    p.pc ∈ ships ∨ kind t = 4 ∧ rank t = 0 ∧ (⟨1,0,1,0,458⟩ : Spot) < p := by
  cases w with
  | full z g =>
    obtain ⟨_,_,_,rfl,e⟩ := pay
    split at e
    · cases e
    rename_i no
    rcases due_full due with ⟨_,_,ship⟩ | ⟨_,rfl⟩
    · exact .inl (ship.resolve_left (no ∘ .inl))
    · exact (no (.inr rfl)).elim
  | empty u g => obtain ⟨w4,r0,_,rfl,_⟩ := pay; exact .inr ⟨w4,r0,by rw [Spot.lt_def]; dsimp only [inStep]; generalize (5*n+g) / steps ℓ = i; omega⟩
  | accFull u => obtain ⟨w4,r0,_,rfl,_⟩ := pay; exact .inr ⟨w4,r0,by earlier⟩
  | accEmpty z => obtain ⟨_,_,_,_,e⟩ := pay; cases e
  | paired u => obtain ⟨_,_,_,_,_,e⟩ := pay; cases e

theorem Pays.pair {ref : Ref} (pay : Pays ℓ w n x t p ref) : w.home / 2 = pair t := by
  cases w <;> simp only [Pays] at pay <;> simp only [Word.home] <;> omega


theorem Pays.late {f : Ref} (due : x ∈ due w) (pay : Pays ℓ w n x t p f) :
    heading 146 < p := by
  have lt : 146 < p.pc := (by decide : ∀ m ∈ payLines, 146 < m) _ (pay.line due).1
  rw [Spot.lt_def]; dsimp only [heading]; omega

private theorem Gives.ship {i : Instr Nat} {s z : State} {r : StepOut Loc} {j : Nat} {op : AsyncOp}
    (h : Contract ℓ text.program) (g : Gives t p i) (ship : p.pc ∈ ships)
    (run : Took Eₜ s i r z) (hit : (r.own[0]?).bind (·[j]?) = some (.issue op)) : op = .bulkMb := by
  cases g with
  | arrive real due names pay told =>
    obtain ⟨_,rfl⟩ := arrival_record (h.mbar names real.off.1 real.off.2) told.2 run
    cases j <;> simp at hit
  | commit all =>
    obtain ⟨w,n,x,_,due,_,_,pay,_⟩ := all 0 (by decide)
    have fit := (pay.line due).2.1
    exact ((by decide : ∀ q ∈ ships, ¬Ref.fits q (.unit 0 0)) _ ship fit).elim
  | load hi big pay brings into placed box =>
    obtain ⟨_,_,_,_,_,rfl,_⟩ := h.box_record hi into placed box run
    cases j <;> simp at hit
    exact hit.symm

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (limit : ∀ t, stop t ≤ (runs t).length)
include a h hr hx ad named inj limit

theorem Window.post_init (ar : (ledger stop X name).Arr w e) :
    ∃ z s k, Began stop name w.home w.line z ∧
      X.ev z = .own s (s,k) 0 (.acc ⟨w.fp,.fresh ⟨w.size,w.size_ok⟩⟩) ∧ X.Cause z e := by
  obtain ⟨n,m,real,x,due,rfl,t,i,c,f,le,slot,op,pay,key⟩ := ar
  obtain ⟨j,b,q,y,ji,hit,spot,wait⟩ := hx.at_gate a h hr ad limit le slot (pay.late due)
  obtain ⟨z,s,k,init,ev,base⟩ := hx.planted a h hr ad limit named inj real pay.pair wait
  refine ⟨z,s,k,init,ev,?_⟩
  have ordinary {e' : E} {o : Ev Loc} (post : X.ev e' = .own t (t,i) 0 o)
      (plain : X.tcgen05 e' = false) : X.BaseCause z e' :=
    base.path (CausalPo.ordinary (hx.events.order wait post (.inl ji)) (by rw [tcgen05,wait]) plain).base
  have payment := hx.paid a h hr ad named real due le slot op pay key
  have obj := (payment.updated.1.modifies (Ring.Mode.upd_obj ..)).obj
  rcases payment with ⟨_,_,_,post⟩|⟨b',code,v,issue,post⟩
  · have plain : X.tcgen05 e = false := by
      rw [tcgen05,post]
      exact Ring.Mode.upd_plain ..
    exact (ordinary post plain).cause (by rintro rfl; rw [ev] at post; cases post)
      (proxy_own ev) (proxy_own post)
  refine .inr (.inr (.inr ⟨⟨_,_,_,_,_,ev⟩,obj,b',by rw [issueOf,post],?_⟩))
  by_cases direct : X.tcgen05 b' = false
  · exact ordinary issue direct
  obtain ⟨_,_,_,_,_,_,key',_,_,_⟩ := Prog.unit_name named post
  rw [key] at key'
  obtain ⟨u,v,rfl⟩ : ∃ u v, f = .unit u v := by
    cases f <;> first | exact ⟨_,_,rfl⟩ | cases key'
  rcases pay.unit due with ship | ⟨w4,r0,past⟩
  · obtain ⟨_,j,eq,_,at_⟩ := Prog.own_name named issue
    cases eq
    obtain ⟨r,row,at_⟩ := Option.bind_eq_some_iff.mp at_
    obtain ⟨st,z',run⟩ := hx.called a h hr ad le row slot op
    have g := gives (x := data st) h (show Made t (wins ℓ t) c.spot from
      ⟨_,List.mem_of_getElem? slot,op,rfl⟩) (pay.line due).1
    have := g.ship h ship run at_
    subst code
    exact (direct (by rw [tcgen05,issue]; rfl)).elim
  have made : Made t (wins ℓ t) ⟨1,0,1,0,458⟩ :=
    (made_iff (by decide : 458 ∈ control)).mpr (.inr (.inl ⟨0,turns_pos h t,.inr (.inl
      ⟨0,by simpa [Role.bodies,role,w4] using steps_pos h,rfl,by simp [Role.inStep,role,w4,r0]⟩)⟩))
  obtain ⟨l,d,g,li,here,at_,fence⟩ := hx.fenced a h hr ad limit le slot made past (f := .tcAfter) (fun _ => rfl)
  have cross : j < l := (sorted_index (tape_sorted _ _) hit here).1.mp (by rw [spot,at_]; earlier)
  have first : X.CausalPo q g := .of (hx.events.order wait fence (.inl cross))
    (.inr (.inr (.inl (by rw [tcAfterFence,fence]))))
  exact base.path (first.base.trans (CausalPo.base (.of (hx.events.order fence issue (.inl li))
    (.inl (by rw [show X.tcgen05 g = true by rw [tcgen05,fence]]; exact (Bool.eq_true_of_not_eq_false direct).symm)))))

theorem Window.observed_init (real : w.Real ℓ) (obj : X.obj e) (mem : X.In e (octet w.home w.off)) :
    ∃ z s k, Began stop name w.home w.line z ∧
      X.ev z = .own s (s,k) 0 (.acc ⟨w.fp,.fresh ⟨w.size,w.size_ok⟩⟩) ∧ X.Cause z e := by
  have lo : w.off < 104 := by have := w.bounds real; omega
  have atW : octet w.home w.off ∈ w.fp := Word.mem_fp.mpr ⟨rfl,le_rfl,by omega⟩
  by_cases wr : X.Writes e
  · have ni : ¬X.IsInit e := by rintro ⟨_,_,ev⟩; simp [Exec.obj,acc?,ev] at obj
    rcases hx.written a h hr ad named lo ni wr mem with ⟨no,_⟩|⟨u,real',ar⟩
    · rw [no] at obj; cases obj
    obtain ⟨_,_,arr⟩ := ar
    have fp := (hx.update a h hr ad named arr).2
    obtain rfl := Word.apart real real' atW (by rw [← fp]; exact mem)
    exact hx.post_init a h hr ad named inj limit ⟨_,_,arr⟩
  obtain ⟨u,n,t,i,c,re,ask,le,slot,op,sc,y,ev⟩ := hx.probe a h hr ad lo mem obj wr
  obtain ⟨_,home,_,lt⟩ := asked (x := id) re ask
  obtain ⟨j,b,q,v,ji,_,_,wait⟩ := hx.at_gate a h hr ad limit le slot (by rw [Spot.lt_def]; dsimp only [heading]; omega)
  obtain ⟨z,s,k,init,ez,base⟩ := hx.planted a h hr ad limit named inj re (by rw [home]; rfl) wait
  rcases ev with ev|⟨rd,ev⟩
  all_goals
    obtain rfl := Word.apart real re atW (by simpa only [Exec.In,Exec.fp,ev,Ev.fp] using mem)
    refine ⟨z,s,k,init,ez,?_⟩
    have path := (CausalPo.ordinary (hx.events.order wait ev (.inl ji)) (by rw [tcgen05,wait]) (by rw [tcgen05,ev])).base
    exact (base.path path).cause (by rintro rfl; rw [ez] at ev; cases ev) (proxy_own ez) (proxy_own ev)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.observed_init
