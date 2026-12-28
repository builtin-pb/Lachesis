import Kernels.MegaMhc.Heads

/-! # A ticket of Norm for partition 1, by lane (0, 1, another) and whether the pair has its second row -/

namespace Lachesis.MegaMhc
open Front Flow

record legNB10two := path 20 true [(3922, .lit 1)] [(3909, false), (3917, false), (3978, false), (4142, false)] 3907 headN [3907]
record legNB10one := path 20 true [(3922, .lit 1)] [(3909, false), (3917, false), (3978, false), (4142, true)] 3907 headN [3907]
record legNB11two := path 20 true [(3922, .lit 1)] [(3909, true), (3917, false), (3978, false), (4142, false)] 3907 headN [3907]
record legNB11one := path 20 true [(3922, .lit 1)] [(3909, true), (3917, false), (3978, true), (4142, true)] 3907 headN [3907]
record legNB1two := path 20 true [(3922, .lit 1)] [(3909, true), (3917, false), (3978, true), (4142, false)] 3907 headN [3907]

end Lachesis.MegaMhc
