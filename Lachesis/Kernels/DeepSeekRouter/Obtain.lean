import Kernels.DeepSeekRouter.Election
import Kernels.DeepSeekRouter.Producer.Trace

namespace Lachesis.Router.Producer
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}

theorem election (P : Tracks H) : Nonempty (Election P) := by
  classical
  have h (t : S.Thread) (ht : t.1.val = 0) := walk H ht (P t).start
  choose d w using h
  exact ⟨⟨d,w⟩⟩

end Lachesis.Router.Producer
