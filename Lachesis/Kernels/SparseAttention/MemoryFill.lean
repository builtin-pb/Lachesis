import Kernels.SparseAttention.MemoryOutgoing
import Kernels.SparseAttention.SafetyGlobal
import Kernels.SparseAttention.SharedPSecure
import Kernels.SparseAttention.BoxPair

/-! # The writing events of a shared input buffer

A clipped transfer may write both a copy and a zero fill. Each
individual byte belongs to just one. The source must be allocated
even for byte zero, where the fallback of hostAt would alias it. -/

namespace Lachesis.SparseAttention.Memory
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {c z i m o : Nat} {a e x : H.E} {op : AsyncOp} {src dst pad : List Loc}
    {v w : Val}

def LocalBytes (c : Nat) (ls : List Loc) := ∀ l ∈ ls, ∃ z, l = sm c z

def GridBytes (ls : List Loc) := ∀ l ∈ ls, l.ByteAt none

theorem GridBytes.host {a : Nat} (h : Setup k d) (b : Arr)
    (lo : b.addr k ≤ a) (hi : a < b.addr k + b.size k) : (Box.hostAt k a).ByteAt none := by
  obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte (Box.buffer h (h.host.buffers b) ⟨lo,hi⟩)
  rw [eq]
  trivial

theorem GridBytes.away (g : GridBytes src) : sm c z ∉ src := by intro h;cases g _ h

theorem LocalBytes.cta (s : LocalBytes t.1 dst) (h : sm c z ∈ dst) : t.1.val = c := by
  obtain ⟨_,eq⟩ := s _ h
  exact (sm_eq eq).1.symm

structure Fill (H : History k d) (c z : Nat) (e : H.E) (t : Thread k)
    (i : Nat) (op : AsyncOp) : Prop where
  head : ∃ u, H.X.ev u = .own t (t,i) 0 (.issue op) ∧ H.X.issueOf e = some u
  written : H.X.Writes e
  localBytes : LocalBytes c (H.X.fp e)
  payload : Payload H c e
  unique : ∀ y f, H.X.ev y = .own t (t,i) 0 (.issue op) → H.X.issueOf f = some y →
    H.X.Writes f → H.X.In f (sm c z) → e = f

private theorem from_grid (he : (k.prog d).Executes H.runs H.X)
    (read : H.X.ev a = .unit x ⟨src,.read .weak (.feed .src) v⟩) (grid : GridBytes src) :
    ∃ n, H.X.rv a = .num n := by
  have rd : H.X.Reads a := by rw [Reads,acc?,read]; rfl
  refine (H.ok.wf.rv_wf _ rd).number fun y l rf => ?_
  have hit := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
  rw [In,Exec.fp,read] at hit
  exact ((History.global_safe he (grid l hit)).feed (Data.unit_read read).1 rf).1

theorem Payload.copied (he : (k.prog d).Executes H.runs H.X)
    (head : H.X.ev x = .own t (t,i) 0 (.issue op))
    (read : H.X.ev a = .unit x ⟨src,.read .weak (.feed .src) v⟩)
    (write : H.X.ev e = .unit x ⟨dst,.copy a⟩) (grid : GridBytes src) : Payload H t.1 e := by
  obtain ⟨n,num⟩ := from_grid he read grid
  have val : H.X.wv e = .num n := by rw [wv,acc?,write]; exact num
  exact ⟨Data.copy write,by rw [originCta,write]; exact H.graph.own_cta head,
    fun _ => by rw [val];rfl,fun _ _ => by rw [val];rfl⟩

theorem Payload.padded (head : H.X.ev x = .own t (t,i) 0 (.issue op))
    (write : H.X.ev e = .unit x ⟨dst,.write .weak 0⟩) : Payload H t.1 e :=
  ⟨Data.unit_write write,by rw [originCta,write]; exact H.graph.own_cta head,
    fun _ => by rw [wv,write,acc?,write];rfl,fun _ _ => by rw [wv,write,acc?,write];rfl⟩

theorem tileFill (he : (k.prog d).Executes H.runs H.X)
    (hr : (H.runs t)[i]? = some (tileRec src dst (mb t.1 o) pad m v w))
    (grid : GridBytes src) (ld : LocalBytes t.1 dst) (lp : LocalBytes t.1 pad)
    (apart : List.Disjoint dst pad) (off : sm c z ∉ mb t.1 o)
    (body : UnitOf H e t i .bulkMb none true) (hit : H.X.In e (sm c z)) :
    Fill H t.1 z e t i .bulkMb := by
  obtain ⟨u,ix,head,one,ev,all⟩ := he.unit_events hr
  have read : H.X.ev (ix 0) = .unit u ⟨src,.read .weak (.feed .src) v⟩ :=
    ev 0 ⟨src,.read .weak (.feed .src) v⟩ rfl
  have copy : H.X.ev (ix 1) = .unit u ⟨dst,.copy (ix 0)⟩ := ev 1 ⟨dst,.copy 0⟩ rfl
  have zero (h : pad ≠ []) : H.X.ev (ix 3) = .unit u ⟨pad,.write .weak 0⟩ :=
    ev 3 ⟨pad,.write .weak 0⟩ (by rw [ite_eq_right (by simpa using h : ¬pad.isEmpty = true)];rfl)
  have shape (f : H.E) (yes : H.X.issueOf f = some u) (inside : H.X.In f (sm c z)) :
      (f = ix 1 ∧ sm c z ∈ dst) ∨ (f = ix 3 ∧ sm c z ∈ pad) := by
    obtain ⟨b,eb⟩ := unitOf_some yes
    obtain ⟨j,bound,rfl⟩ := all f b eb
    rcases j with _|_|_|_|j
    · rw [In,Exec.fp,read] at inside
      exact (grid.away inside).elim
    · exact .inl ⟨rfl,by rw [In,Exec.fp,copy] at inside;exact inside⟩
    · have sig := ev 2 (.signal (mb t.1 o) (.mb 0 (-m)) w) rfl
      rw [In,Exec.fp,sig] at inside
      exact (off inside).elim
    · have nz : pad ≠ [] := by rintro rfl; simp at bound
      rw [In,Exec.fp,zero nz] at inside
      exact .inr ⟨rfl,inside⟩
    · split at bound <;> simp at bound <;> omega
  obtain ⟨y,hy,ey⟩ := body.head
  obtain rfl := one _ _ hy
  have here := shape _ ey hit
  have cta : t.1.val = c := here.elim (fun h => ld.cta h.2) (fun h => lp.cta h.2)
  refine ⟨body.head,body.writes.mpr rfl,?_,?_,?_⟩
  · rcases here with ⟨rfl,_⟩|⟨rfl,h⟩
    · rw [Exec.fp,copy];exact ld
    · rw [Exec.fp,zero (List.ne_nil_of_mem h)];exact lp
  · rcases here with ⟨rfl,_⟩|⟨rfl,h⟩
    · exact .copied he head read copy grid
    · exact .padded head (zero (List.ne_nil_of_mem h))
  · intro y f hy hf _ inside
    obtain rfl := one _ _ hy
    rw [cta] at inside
    rcases here with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases shape _ hf inside with ⟨rfl,g⟩|⟨rfl,g⟩
    · rfl
    · exact (apart h g).elim
    · exact (apart g h).elim
    · rfl

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.tileFill
