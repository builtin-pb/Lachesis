import Kernels.FA4Backward.Main.Multiply
import Kernels.FA4Backward.Main.Span

/-! # Executing the paired MMA instructions

dQ has an election and a branch around each individual multiply.
The other products guard eight instructions with the result of one
election. The guard consumes no warp meeting. Only an issuing lane
adds a record to the log.
-/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {t : S.Thread} {D : Setup S} {p : Product t}
    {pc m n g : Nat} {K : State → Prop} {b : Regs}
    {log : List Record} {f : List Act} {done : List Record → Prop}
    {rd ra rb ri en : Src Reg} {at_ : Option Nat} {ms : List (Src Reg)}

def Act.mma (p : Product t) : Act := .localStep fun r => ∃ u v, r = p.record u v

/-- An issuing lane, either unguarded or with a true predicate. -/
theorem Active.mma (h : Active D t) {guard : Guard Nat} (ready : p.Ready)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (guard,.mma .f16 rd 0 ra at_ rb ri ms none en))
    (hg : ∀ s, At K s pc m b → guard.eval (S.prog.env t) s = some true)
    (hx : ∀ s, At K s pc m b →
      (S.prog.env t).mmaOf s .f16 rd 0 ra at_ rb ri ms none en = some p.x)
    (cont : ∀ u v, (script t done).Walk t K n (pc+1) m b f (p.record u v :: log)) :
    (script t done).Walk t K (n+1) pc m b (.mma p :: f) log := by
  intro s hs
  have hl := hs.fetch h.text hp hc
  have yes := hg s hs
  have can : Can (S.prog.env t) s (.mma .f16 rd 0 ra at_ rb ri ms none en) :=
    ⟨.all,.all,_,_,ready.step D (hx s hs) _ _⟩
  refine .inr (.inr ⟨can.valid hl yes, fun r z hv _ => .inl ?_⟩)
  obtain ⟨u,v,did⟩ := took hl yes hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((ready.step D (hx s hs) u v).symm.trans did))
  refine ⟨some (.mma p),(f,p.record u v :: log),?_,cont u v _ hs.next⟩
  refine ⟨rfl,rfl,rfl,⟨⟨u,v,rfl⟩,?_⟩,?_,rfl⟩
  · intro l o ins meet
    obtain ⟨st,hst,mem⟩ := meet.mem
    obtain rfl := List.mem_singleton.mp hst
    simp at mem
  · intro point eq
    cases eq

/-- The lookup is exactly the elected predicate left by `election`.
When it is false the lane advances with neither an issue nor a log entry. -/
theorem Active.elected_mma (h : Active D t) (ready : p.Ready)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (some (g,true),.mma .f16 rd 0 ra at_ rb ri ms none en))
    (hg : b.lookup g = some (ind (lane t = leader D t)))
    (hx : ∀ s, At K s pc m b →
      (S.prog.env t).mmaOf s .f16 rd 0 ra at_ rb ri ms none en = some p.x)
    (cont : ∀ (u : Told) (v : Pick), (script t done).Walk t K n (pc+1) m b f
      (if lane t = leader D t then p.record u v :: log else log)) :
    (script t done).Walk t K (n+1) pc m b
      (gate (lane t = leader D t) [.mma p] ++ f) log := by
  by_cases yes : lane t = leader D t
  · rw [gate,ite_eq_left yes,List.cons_append,List.nil_append]
    refine h.mma ready hp hc (fun s hs => ?_) hx ?_
    · rw [hs.guard hg,ind_one yes]; rfl
    · intro u v
      simpa only [ite_eq_left yes] using cont u v
  rw [gate,ite_eq_right yes,List.nil_append]
  refine Go.skip h.text hp hc (fun s hs => ?_) ?_
  · rw [hs.guard hg,ind_zero yes]; rfl
  · specialize cont .all .all
    rw [ite_eq_right yes] at cont
    exact cont

private theorem even_text (h : Active D t) (he : block t%2 = 0) :
    OfText (S.prog.env t) backward.line 3164 0 := by
  simpa only [he,Nat.zero_mul] using h.text

variable {q i a o dst w : Nat} {acc : Bool}

/-- PCs 1179 through 1268 and 1406 through 1495. `Span.pick` handles
the preceding branch. Both descriptor words name the same key group. -/
theorem Active.dq_mma (h : Active D t) (he : block t%2 = 0)
    (hq : q < 2) (hi : i < 8) (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.mma .f16 rd 0 ra none rb ri ms none en))
    (hd : opd 0 b rd = some 64)
    (ha : opd 0 b ra = some (dqWord 181248 q i))
    (hb : opd 0 b rb = some (dqWord 148480 q i))
    (hid : opd 0 b ri = some 136414352)
    (hm : vals 0 b ms = some (List.replicate 8 0))
    (hen : opd 0 b en = some w) (enable : (w != 0) = acc)
    (cont : ∀ u v, (script t done).Walk t K n (pc+1) m b f
      ((Product.dq t q i acc).record u v :: log)) :
    (script t done).Walk t K (n+1) pc m b (.mma (.dq t q i acc) :: f) log := by
  refine h.mma (Product.ready_dq h he hq hi acc) hp hc (fun _ _ => rfl) ?_ cont
  intro s hs
  have tx := even_text h he
  simp only [Env.mmaOf,hs.kn.opd tx hd,hs.kn.opd tx ha,hs.kn.opd tx hb,
    hs.kn.opd tx hid,hs.kn.opds tx hm,hs.kn.opd tx hen,idesc_dq,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,enable]
  rfl

/-- K with Q, or V with G. Only instruction zero starts without C. -/
theorem Active.score_mma (h : Active D t) (he : block t%2 = 0)
    (hA : a = 17408 ∨ a = 50176) (hB : o = 1024 ∨ o = 115712)
    (hD : dst = 0 ∨ dst = 256) (hi : i < 8)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (some (g,true),.mma .f16 rd 0 ra none rb ri [] none en))
    (hg : b.lookup g = some (ind (lane t = leader D t)))
    (hd : opd 0 b rd = some dst)
    (ha : opd 0 b ra = some (scoreMma a o dst i).a)
    (hb : opd 0 b rb = some (scoreMma a o dst i).b)
    (hid : opd 0 b ri = some 270533776)
    (hen : opd 0 b en = some (if i = 0 then 0 else 1))
    (cont : ∀ u v, (script t done).Walk t K n (pc+1) m b f
      (if lane t = leader D t then (Product.score t a o dst i).record u v :: log else log)) :
    (script t done).Walk t K (n+1) pc m b
      (gate (lane t = leader D t) [.mma (.score t a o dst i)] ++ f) log := by
  refine h.elected_mma (Product.ready_score h he hA hB hD hi) hp hc hg ?_ cont
  intro s hs
  have tx := even_text h he
  have addr : tmemAt dst 0 0 = dst := by unfold tmemAt; omega
  have enable : ((if i = 0 then 0 else 1 : Nat) != 0) = (i != 0) := by
    by_cases h0 : i = 0 <;> simp [h0]
  simp only [Env.mmaOf,hs.kn.opd tx hd,hs.kn.opd tx ha,hs.kn.opd tx hb,
    hs.kn.opd tx hid,hs.kn.opd tx hen,idesc_score,List.mapM_nil,addr,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,enable]
  rfl

/-- Packed P with G, or packed H with Q. The A offset belongs to the
instruction. The register itself contains the first column of P or H. -/
theorem Active.kv_mma (h : Active D t) (he : block t%2 = 0)
    (hA : a = 0 ∨ a = 256) (hB : o = 82944 ∨ o = 99328)
    (hi : i < 8) (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (some (g,true),.mma .f16 rd 0 ra (some (8*i)) rb ri [] none en))
    (hg : b.lookup g = some (ind (lane t = leader D t)))
    (hd : opd 0 b rd = some (a+128)) (ha : opd 0 b ra = some a)
    (hb : opd 0 b rb = some (kvMma a o i acc).b)
    (hid : opd 0 b ri = some 270599312)
    (hen : opd 0 b en = some w) (enable : (w != 0) = acc)
    (cont : ∀ u v, (script t done).Walk t K n (pc+1) m b f
      (if lane t = leader D t then (Product.kv t a o i acc).record u v :: log else log)) :
    (script t done).Walk t K (n+1) pc m b
      (gate (lane t = leader D t) [.mma (.kv t a o i acc)] ++ f) log := by
  refine h.elected_mma (Product.ready_kv h he hA hB hi acc) hp hc hg ?_ cont
  intro s hs
  have tx := even_text h he
  have addr : tmemAt (a+128) 0 0 = a+128 := by unfold tmemAt; omega
  simp only [Env.mmaOf,hs.kn.opd tx hd,hs.kn.opd tx ha,hs.kn.opd tx hb,
    hs.kn.opd tx hid,hs.kn.opd tx hen,idesc_kv,List.mapM_nil,addr,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,enable]
  rfl

end Lachesis.Backward.Main
