import Kernels.MegaMhc.Heads

/-! # The legs of Mix, warps 16 to 19. A token's body by lanes (0–3, 4–7, 8–19, 20–23, 24–31), `1` where there is one pass; `P` a further pass; `E` what is stored, `h` where nothing is; `L`: the last -/

namespace Lachesis.MegaMhc
open Front Flow

record legMGo := path 17 true [] [(3702, false)] 462 (carry 2) [3734]
record legMN := path 17 true [] [(3702, true)] 462 (carry 2) [3886]
record legMB0 := path 17 true [] [(3743, false), (3812, false), (3820, false), (3826, false), (3854, false)] 3734 headM [3856]
record legMB01 := path 17 true [] [(3743, false), (3812, false), (3820, false), (3826, false), (3854, true)] 3734 headM [3873]
record legMB1 := path 17 true [] [(3743, false), (3812, false), (3820, false), (3826, true), (3854, false)] 3734 headM [3856]
record legMB11 := path 17 true [] [(3743, false), (3812, false), (3820, false), (3826, true), (3854, true)] 3734 headM [3873]
record legMB2 := path 17 true [] [(3743, false), (3812, false), (3820, true), (3826, true), (3854, false)] 3734 headM [3856]
record legMB21 := path 17 true [] [(3743, false), (3812, false), (3820, true), (3826, true), (3854, true)] 3734 headM [3873]
record legMB3 := path 17 true [] [(3743, true), (3812, false), (3820, true), (3826, true), (3854, false)] 3734 headM [3856]
record legMB31 := path 17 true [] [(3743, true), (3812, false), (3820, true), (3826, true), (3854, true)] 3734 headM [3873]
record legMB4 := path 17 true [] [(3743, true), (3812, true), (3820, true), (3826, true), (3854, false)] 3734 headM [3856]
record legMB41 := path 17 true [] [(3743, true), (3812, true), (3820, true), (3826, true), (3854, true)] 3734 headM [3873]
record legMP := path 17 true [] [(3872, true)] 3856 headMp [3856]
record legMPL := path 17 true [] [(3872, false)] 3856 headMp [3873]
record legME := path 17 true [] [(3874, false), (3885, true)] 3873 headMe [3734]
record legMEL := path 17 true [] [(3874, false), (3885, false)] 3873 headMe [3886]
record legMEh := path 17 true [] [(3874, true), (3885, true)] 3873 headMe [3734]
record legMEhL := path 17 true [] [(3874, true), (3885, false)] 3873 headMe [3886]

end Lachesis.MegaMhc
