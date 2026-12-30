-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Moving
public import PrimePeriod.CrossingConclusion
@[expose] public section
namespace PrimePeriod.Crossing

/-- Under the profile and offset hypotheses of Lemma 3.1, the two signs
cannot both give a lower bound on periodic Lipschitz loops and sequences
of bounded cost with uniformly diverging exponential weight. -/
theorem lemma31 : Lemma31 :=
  two_sign_of_integral moving_integral

end PrimePeriod.Crossing
