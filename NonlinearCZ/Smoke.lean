module

import Homogenization.Sobolev.Foundations.QuantitativeCutoff

/-! A dependency smoke test, not a proof of an estimate from the paper. -/

namespace NonlinearCZ

open Homogenization

example {n : ℕ} (x₀ : Vec n) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    Nonempty (QuantitativeBallCutoff x₀ r R) :=
  ⟨QuantitativeBallCutoff.canonical x₀ r R hr hrR⟩

end NonlinearCZ
