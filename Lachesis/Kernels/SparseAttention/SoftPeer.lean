import Kernels.SparseAttention.SoftPeerFeed
import Kernels.SparseAttention.SoftTraceFinish

/-! # The same head in the opposite pair of warps -/

namespace Lachesis.SparseAttention.Soft
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {runs : Thread k → List Rec}
  {s t : Thread k} {xs ys : List Tree.Item} {m m' i j : Nat}

structure Partners (s t : Thread k) : Prop where
  block : s.1 = t.1
  small : wp t < 4
  warp : wp s = peer (wp t)
  lane : ln s = ln t

namespace Partners

theorem of_head {b g h : Nat} (block : s.1 = t.1) (hb : b < 2) (hg : g < 2) (hh : h < 32)
    (source : s.2.val = 64*(1-b)+32*g+h) (dest : t.2.val = 64*b+32*g+h) : Partners s t := by
  refine ⟨block,by unfold wp; omega,?_,by unfold ln; omega⟩
  rw [show wp s = 2*(1-b)+g by unfold wp; omega,show wp t = 2*b+g by unfold wp; omega]
  interval_cases b <;> interval_cases g <;> rfl

private theorem offset (p : Partners s t) : 4*s.2.val = other t := by
  have eq : ∀ i < 128, 4*(32*peer (i/32)+i%32) = 4*i ^^^ 256 := by decide +kernel
  have here : s.2.val = 32*wp s + ln s := by unfold wp ln; omega
  rw [here,p.warp,p.lane]
  exact eq t.2 (by have h := p.small; unfold wp at h; omega)

/-- The lane sends every score from its other block. The mate reads
both 8-byte halves at the same offset. -/
theorem scores (p : Partners s t)
    {f g u v : Nat → Nat} (sent : Exchange s m ys f g) (recv : Exchange t m' xs u v)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (fromPeer : ∀ l < 8, ∀ w x, ys[10+l]? = some w → xs[19+l]? = some x →
      ∀ a < 2, Feed X runs s t w x a) :
    ∀ l < 8, ∀ a < 2, v (2*l+a) = bits (quad f l) (64*a) 64 := by
  intro l hl a ha'
  obtain ⟨w,hw,put,-⟩ := sent.send l hl
  obtain ⟨x,hx,take,v0,v1⟩ := recv.read l hl
  let o := exchange (wp t) (ln t) l
  have invol : peer (wp s) = wp t := by rw [p.warp]; unfold peer; simp
  have store : w.recd =
      ⟨[[.acc ⟨smBytesAt s.1 (exchange (peer (wp s)) (ln s) l) 16,
        .write .weak (quad f l % 2^(8*16))⟩]],[]⟩ := put.effect
  rw [p.block,p.lane,invol] at store
  have read : x.recd =
      ⟨[[.acc ⟨smBytesAt t.1 (o+0*8) 8,.read .weak .ret (x.told.own 0)⟩,
        .acc ⟨smBytesAt t.1 (o+1*8) 8,.read .weak .ret (x.told.own 1)⟩]],[]⟩ := take.effect
  have inbound := (fromPeer l hl w x hw hx a ha').word
    (c := t.1) (o := o) (W := 16) (a := a*8) (n := 8) (v := quad f l) exe ha
    (by rw [store]; rfl) (by rw [read]; interval_cases a <;> rfl) (by omega)
  rw [show 8*(a*8) = 64*a by omega] at inbound
  have word : v (2*l+a) = values 8 x.told x.pick a := by interval_cases a; exact v0; exact v1
  exact word.trans inbound

/-- Both the per-tile peak and the final sum use this one-word protocol. -/
theorem scalar (p : Partners s t) {base a b : Nat}
    (sent : Site ys i m (Tree.store 4 [smBytesAt s.1 (base+4*s.2.val) 4] [a] .done))
    (recv : Site xs j m'
      (.ask (Tree.read [smBytesAt t.1 (base+other t) 4] (fun _ _ => True)) fun _ _ => .done)
      (fun x => b = values 4 x.told x.pick 0))
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (fromPeer : ∀ w x, ys[i]? = some w → xs[j]? = some x → Feed X runs s t w x 0) :
    b = a%2^32 := by
  obtain ⟨w,hw,put,-⟩ := sent
  obtain ⟨x,hx,take,eq⟩ := recv
  have store : w.recd =
      ⟨[[.acc ⟨smBytesAt s.1 (base+4*s.2.val) 4,.write .weak (a%2^(8*4))⟩]],[]⟩ := put.effect
  rw [p.block,p.offset] at store
  have read : x.recd =
      ⟨[[.acc ⟨smBytesAt t.1 (base+other t) 4,.read .weak .ret (x.told.own 0)⟩]],[]⟩ := take.effect
  have inbound := (fromPeer w x hw hx).word (c := t.1) (o := base+other t) (W := 4)
    (a := 0) (n := 4) (v := a) exe ha (by rw [store]; rfl) (by rw [read]; rfl) (by decide)
  rw [eq,inbound]
  simp only [bits,Nat.mul_zero,pow_zero,Nat.div_one]

end Partners
end Lachesis.SparseAttention.Soft

#print axioms Lachesis.SparseAttention.Soft.Partners.scores
#print axioms Lachesis.SparseAttention.Soft.Partners.scalar
