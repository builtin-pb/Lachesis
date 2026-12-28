import Kernels.FA4Backward.Main.PortHead
import Kernels.FA4Backward.Main.PortRole

/-! # Exhaustive census of updates, tests and initializations -/

namespace Lachesis.Backward.Main.Port
open Front Setup Exec

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {r : Record} {i j m c d p q : Nat} {a : Act} {e : H.E}

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

inductive View (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) (e : H.E) : Prop where
  | ordinary (tag : key H e = none) (room : ∀ l ∈ H.X.fp e, clear 1024 l)
  | init {c p : Nat} (hp : p ∈ Init.offsets) (tag : key H e = some false)
      (fresh : Init.Seeded D H pos c p e)
  | use {t : S.Thread} {j c p : Nat} (hp : p ∈ Init.offsets) (tag : key H e = some true)
      (hit : Receipt D H pos t j e c p (plan D H pos).arr (plan D H pos).wait)

theorem ordinary (ok : check (fun _ => False) 1024 (key H e) (H.X.fp e)) : View D H pos e := by
  cases eq : key H e with
  | none => exact .ordinary eq (eq ▸ ok : check (fun _ => False) 1024 none _)
  | some b =>
    rw [eq] at ok
    cases b with
    | false => exact False.elim ok
    | true =>
      obtain ⟨_,_,hf,_⟩ := ok
      exact hf.elim

theorem initial (h : Active D t) (entry : (Load.lead D t)[j]? = some a)
    (hr : (H.runs t)[pos t j]? = some r) (form : shape t a m r)
    (ev : AtIssue H t (pos t j) e) : View D H pos e := by
  rcases header entry with head|⟨i,p,b,rfl,early,rfl⟩
  · exact ordinary (performed ev hr (head.clean h form))
  obtain ⟨rfl,_⟩ := form
  obtain ⟨k,z,x,hit,he⟩ := ev.direct hr rfl
  cases k <;> cases z <;> simp [seed] at hit
  subst x
  exact .init (c:=block t) (p:=p) (Init.valid_count (Init.marked early)).1
    (by rw [key,acc?,he]; rfl) ⟨t,h,rfl,i,b,early,hr,he⟩

theorem classify
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (ni : ¬H.X.IsInit e) (which : (H.X.ctaOf e).1 = 1) : View D H pos e := by
  obtain ⟨t,h,i,r,pres,hr,ev⟩ := source ni which D
  rcases (emb t h).observed hr pres with silent|⟨j,a,m,entry,rfl,form,_⟩
  · exact ordinary (performed ev hr (quiet silent))
  have splitAt : actions D t = Load.lead D t ++ role D t := by
    rw [Load.lead,List.append_assoc]; rfl
  have loc := entry
  rw [splitAt] at loc
  by_cases first : j < (Load.lead D t).length
  · rw [List.getElem?_append_left first] at loc
    exact initial h loc hr form ev
  rw [List.getElem?_append_right (by omega)] at loc
  have idx : j = (Load.lead D t).length + (j - (Load.lead D t).length) := by omega
  have recOk := safe_role h form loc (by rw [← idx]; exact entry)
  have ok := performed ev hr recOk
  cases tag : key H e with
  | none =>
    rw [tag] at ok
    exact .ordinary tag ok
  | some b =>
    rw [tag] at ok
    cases b with
    | false => exact False.elim ok
    | true =>
      obtain ⟨c,p,hp,fp⟩ := ok
      exact .use hp tag (receipt h (emb t h) entry loc idx hr form ev tag hp fp)

theorem updates
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (a : H.E) (which : (H.X.ctaOf a).1 = 1) (mb : H.X.mbUpdate a) :
    ∃ w, (plan D H pos).Arr w a := by
  obtain ⟨flag,wr⟩ := update mb
  have ni : ¬H.X.IsInit a := by
    rintro ⟨_,_,ev⟩
    simp [mbUpdate,upd?,acc?,ev] at mb
  cases classify emb ni which with
  | ordinary tag => rw [tag] at flag; contradiction
  | init _ tag => rw [tag] at flag; contradiction
  | use _ _ b => exact ⟨_,b.update wr⟩

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.updates
