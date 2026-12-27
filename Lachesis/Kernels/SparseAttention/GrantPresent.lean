import Kernels.SparseAttention.GrantLifetime
import Kernels.SparseAttention.HangIssue

/-! # The grant in every prefix with issued uses or a deallocation -/

namespace Lachesis.SparseAttention.Grant
open Front Exec History Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {c h z j : Nat} {e x a : H.E} {b : Bool}

private theorem entered (hw : wp t = 2) (hl : ln t = 0)
    (en : H.Entered t j) (past : H.Past t j) :
    ∃ x, Edge H t.1 x false := by
  obtain ⟨l,v,_,lt,hr,_⟩ := permit_seen hw hl past en
  have prior : H.Past t l := fun i hi => past _ (hi.trans lt)
  obtain ⟨i,u,q,x,hg,_⟩ := grant_seen hw hl prior hr (.inl rfl)
  have before : i < l := grant_before hg hr (m := 4) (o := ⟨124,0⟩) (ins := v.ins)
    ⟨0,0,rfl⟩ (by decide) (by decide)
  obtain ⟨g,hg'⟩ := prior i before i le_rfl (p := 3) (q := 0)
    (z := .acc ⟨rectangle t.1 0 128 512,.rmw .weak (.alloc (q.num 0) 16) none (u.own 4)⟩)
    (by rw [own_at hg]; simp [grantRecord,Tree.met,Tree.allocTail,hl])
  exact ⟨g,.grant rfl hw hl hg hg'⟩

theorem present_return (free : Edge H c e true) : ∃ x, Edge H c x false := by
  cases free with
  | @free t _ _ _ _ _ hc hw _ hr shape last he =>
    let u : Thread k := (t.1,⟨64,by rw [H.setup.nthreads]; decide⟩)
    obtain ⟨j,a,s,en,ea⟩ := free_prior hr hw shape last he (u := u) rfl
    rw [← hc]
    exact entered (t := u) (by simp [u,wp]) (by simp [u,ln]) en (H.past_of ea)

theorem present (clock : Bank.Clock H) (hit : H.X.In e (.cell c h z))
    (iss : H.X.issueOf e ≠ none) : (∃ x, Edge H c x false) ∧ h < 128 ∧ z < 512 := by
  obtain ⟨t,i,w,p,I,s,op,y,b,rfl,lo,use⟩ := Memory.tensor clock hit iss
  obtain ⟨v,ev,hv⟩ := use.body.head
  obtain ⟨f,j,start,lt,hf⟩ := Memory.tensor_after clock hit hv ev
  let u : Thread k := (t.1,⟨64,by rw [H.setup.nthreads]; decide⟩)
  obtain ⟨n,a,r,en,ea,_⟩ := crossing (u := u) (t := t) rfl start hf
  refine ⟨entered (t := u) (by simp [u,wp]) (by simp [u,ln]) en (H.past_of ea),lo,?_⟩
  cases use.site with
  | copy _ hi _ | query _ _ hi _ => have := Layout.q_range hi; omega
  | _ => omega

theorem Edge.hits (a : Edge H c e b) (lo : h < 128) (hi : z < 512) :
    H.X.In e (.cell c h z) := by
  have mem : Loc.cell c h z ∈ rectangle c 0 128 512 :=
    mem_rectangle.mpr ⟨h,lo,z,hi,by rw [Nat.zero_add]⟩
  cases a with
  | grant _ _ _ _ he | free _ _ _ _ _ _ he => simpa only [In,Exec.fp,he,Ev.fp] using mem

theorem Edge.coordinates {l : Loc} (a : Edge H c e b) (hit : H.X.In e l) :
    ∃ h < 128, ∃ z < 512, l = .cell c h z := by
  have mem : l ∈ rectangle c 0 128 512 := by
    cases a with
    | grant _ _ _ _ he | free _ _ _ _ _ _ he => simpa only [In,Exec.fp,he,Ev.fp] using hit
  obtain ⟨h,lo,z,hi,eq⟩ := mem_rectangle.mp mem
  exact ⟨h,lo,z,hi,by rw [eq,Nat.zero_add]⟩

theorem Edge.kind (a : Edge H c e b) :
    H.X.obj e = true ∧ H.X.Reads e ∧ H.X.Writes e ∧ ¬H.X.IsInit e ∧ H.X.issueOf e = none := by
  cases a with
  | grant _ _ _ _ he | free _ _ _ _ _ _ he =>
    exact ⟨by rw [obj,acc?,he];rfl,by rw [Reads,acc?,he];rfl,by rw [Writes,he,acc?,he];rfl,
      not_init_own he,by rw [issueOf,he]⟩

end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.present
