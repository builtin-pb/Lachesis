import Kernels.DeepSeekRouter.Cells
import Proofs.Kit.Faults

/-! # Reading one of the words broadcast by a CTA

One non-initial store per word suffices. A read brings that store
into the graph through the block barrier, which excludes an initial
source independently on all four bytes. -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {r : Region} {c p i j n : Nat} {a b : H.E} {l : Location} {t u : S.Thread} {v : Val}

structure Broadcast (H : History g S A B) (r : Region) (c p : Nat) : Prop where
  unique : ∀ {a b l}, l ∈ r.word c p →
    H.X.Writes a → ¬H.X.IsInit a → H.X.In a l →
    H.X.Writes b → ¬H.X.IsInit b → H.X.In b l → a = b
  sent : ∀ {b l}, l ∈ r.word c p → H.X.Reads b → H.X.In b l →
    ∃ a, H.X.Writes a ∧ ¬H.X.IsInit a ∧ H.X.fp a = r.word c p ∧ H.X.Cause a b

namespace Broadcast
variable (h : Broadcast H r c p)
include h

theorem safe (hl : l ∈ r.word c p) : ¬H.X.RaceAt l := by
  rintro ⟨a,b,wr,op,na,nb,ha,hb,unit,atomic,order,_⟩
  have ne := ne_of_conflict wr na unit atomic
  rcases op with rd|wb
  · obtain ⟨w,write,ni,fp,ca⟩ := h.sent hl rd hb
    obtain rfl := h.unique hl write ni (by rwa [In,fp]) wr na ha
    exact order ca
  exact ne (h.unique hl wr na ha wb nb hb)

theorem source (ev : H.X.ev b = .own t (t,i) 0
    (.acc ⟨r.word c p,.read .weak .ret v⟩)) :
    ∃ a, H.X.Writes a ∧ ¬H.X.IsInit a ∧ H.X.fp a = r.word c p ∧ H.X.Cause a b := by
  have first : r.byte c (4*p+0) ∈ r.word c p := Region.mem.mpr ⟨0,by decide,rfl⟩
  exact h.sent first (by rw [Exec.Reads,acc?,ev]; rfl) (by rwa [In,Region.fp ev])

theorem value (rd : H.X.ev b = .own t (t,i) 0 (.acc ⟨r.word c p,.read .weak .ret v⟩))
    (wr : H.X.ev a = .own u (u,j) 0 (.acc ⟨r.word c p,.write .weak n⟩))
    (lt : n < 2^32) (cause : H.X.Cause a b) : v = .num n := by
  have ne : a ≠ b := by intro eq; subst a; rw [rd] at wr; simp at wr
  have write : H.X.Writes a := by rw [Writes,acc?,wr]; rfl
  have delivered := from_words (v:=n) H.ok (show H.X.Reads b by rw [Exec.Reads,acc?,rd]; rfl)
    (Region.fp rd) (fun _ hit => Region.bits H hit) (by rw [Region.length]; exact lt)
  have eq : H.X.rv b = v := by simp [rv,acc?,rd]
  rw [← eq]
  apply delivered
  intro w l rf
  obtain ⟨ww,_,hw,hb⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,Region.fp rd] at hb
  have ha : H.X.In a l := by rwa [In,Region.fp wr]
  have ni : ¬H.X.IsInit w := fun init =>
    H.ok.no_read_init rf init write ha (not_init_own wr) ne cause
  obtain rfl := h.unique hb ww ni hw write (not_init_own wr) ha
  exact ⟨Region.fp wr,by simp [wv,acc?,wr]⟩

end Broadcast
end Lachesis.Router.Cluster
