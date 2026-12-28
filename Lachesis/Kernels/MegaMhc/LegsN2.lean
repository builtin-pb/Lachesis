import Kernels.MegaMhc.Heads

/-! # A ticket of Norm for partition 2, by lane (0, 1, another) and whether the pair has its second row -/

namespace Lachesis.MegaMhc
open Front Flow

record legNB20two := path 20 true [(3922, .lit 2)] [(3909, false), (3917, false), (3978, false), (4142, false)] 3907 headN [3907]
record legNB20one := path 20 true [(3922, .lit 2)] [(3909, false), (3917, false), (3978, false), (4142, true)] 3907 headN [3907]
record legNB21two := path 20 true [(3922, .lit 2)] [(3909, true), (3917, false), (3978, false), (4142, false)] 3907 headN [3907]
record legNB21one := path 20 true [(3922, .lit 2)] [(3909, true), (3917, false), (3978, true), (4142, true)] 3907 headN [3907]
record legNB2two := path 20 true [(3922, .lit 2)] [(3909, true), (3917, false), (3978, true), (4142, false)] 3907 headN [3907]

end Lachesis.MegaMhc
