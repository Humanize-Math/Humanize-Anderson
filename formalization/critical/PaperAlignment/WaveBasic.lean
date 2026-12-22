import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The four-dimensional sample and its scalar range projection. -/
noncomputable section
namespace Critical.Waves

abbrev WaveIndex (n : ℕ) := Fin 4 → Fin n

def squareMean {n : ℕ} (v : WaveIndex n → ℝ) : ℝ := (∑ k, (v k)^2) / (n:ℝ)^4

def estimate {n : ℕ} (v : WaveIndex n → ℝ) : ℝ :=
  max (1/(n:ℝ)^2) (min 1 (squareMean v))

theorem estimate_continuous {n : ℕ} : Continuous (estimate (n := n)) := by
  unfold estimate squareMean
  fun_prop

end Critical.Waves
end
