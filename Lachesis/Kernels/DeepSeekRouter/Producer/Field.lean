import Kernels.DeepSeekRouter.Producer.Entry

/-! # Accessing the by-value parameter record -/

namespace Lachesis.Router.Producer

open Front Flow

variable {S : Launches} {a b : Launched} {t : S.Thread} {g : Gate}
    {T : LaneTrack (S := S) t} {i j pc m : Nat} {r : Regs} {rs : Acts}
    {x y n v w : Nat} {u : Src Reg}

noncomputable def param (g : Gate) (t : S.Thread) (o n v : Nat) : Record :=
  argumentRead (S := S) t.1 (arg g) o n (.num v)

noncomputable def pairParam (g : Gate) (t : S.Thread) (o n v w : Nat) : Record :=
  pairRead (S := S) t.1 (arg g) o n (.num v) (.num w)

theorem W.get (p : W T g i j pc m r rs)
    (H : History g S a b) (ht : t.1.val = 0) (o : Nat)
    (_hc : fp32.line pc = (none, .ld .weak (.sp .param) n [x] u))
    (hs : Site pc fun f => (none, .ld .weak (.sp .param) n [reg f x] (src f u)))
    (ha : opd 0 r u = some (262144 + o)) (hn : 0 < n)
    (hal : 8 % n = 0) (ho : o % n = 0) (he : o+n ≤ 224)
    (hv : field a.ℓ o n = v) :
    W T g i (j+1) (pc+1) m ((x,v)::r) (rs ++ [(j,param (S := S) g t o n v)]) := by
  have arg₀ := argument H ht
  have ⟨hb,hsize,halign⟩ := address g
  refine ⟨p.text,?_⟩
  rw [hs.next]
  exact p.run.loadFieldAt H (o:=o) p.text (hs.bound g) (hs.real g)
    (by rw [hb,bank_opd,ha]) hn arg₀ (by rw [halign]; exact hal) ho
    (by rw [hsize]; exact he) (by rw [first H ht]; exact hv) (Allow.argument ..)

theorem W.getPair (p : W T g i j pc m r rs)
    (H : History g S a b) (ht : t.1.val = 0) (o : Nat)
    (_hc : fp32.line pc = (none, .ld .weak (.sp .param) 4 [x,y] u))
    (hs : Site pc fun f => (none, .ld .weak (.sp .param) 4 [reg f x,reg f y] (src f u)))
    (ha : opd 0 r u = some (262144 + o)) (ho : o % 8 = 0) (he : o+8 ≤ 224)
    (hv : field a.ℓ o 4 = v) (hw : field a.ℓ (o+4) 4 = w) :
    W T g i (j+1) (pc+1) m ((y,w)::(x,v)::r)
      (rs ++ [(j,pairParam (S := S) g t o 4 v w)]) := by
  have arg₀ := argument H ht
  have ⟨hb,hsize,halign⟩ := address g
  have hv' : (S.launches[t.1].ℓ.arg 0).field o 4 = v := by rw [first H ht]; exact hv
  have hw' : (S.launches[t.1].ℓ.arg 0).field (o+4) 4 = w := by rw [first H ht]; exact hw
  have hp := pairSupplied (o := o) (n := 4) arg₀ (H.param_names t.1)
  rw [hv',hw'] at hp
  refine ⟨p.text,?_⟩
  rw [hs.next]
  exact p.run.loadPairAt H (o:=o) p.text (hs.bound g) (hs.real g)
    (by rw [hb,bank_opd,ha]) (by decide) arg₀ (by rw [halign]) ho
    (by rw [hsize]; exact he) hv' hw' (Allow.pair _ _ _ _ _ _ hp) (fun _ h => h.fields)

end Lachesis.Router.Producer
