import Critical.LoopSpectrum

/-! Spectral density for the variance and its central contraction. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass
open scoped Topology
set_option maxHeartbeats 420000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) (p : X) {t : ℝ}

def density (m : UnitTorusMollifier) (p : X) : ℝ :=
  ((spectrum m p)^2 + spectrum m p) / 2

theorem density_nonneg : 0 ≤ density m p :=
  div_nonneg (add_nonneg (sq_nonneg _) (spectrum_range m p).1) (by norm_num)

theorem density_le_one : density m p ≤ 1 := by
  obtain ⟨hl,hu⟩ := spectrum_range m p
  unfold density
  linarith only [hu, pow_le_one₀ hl hu (n := 2)]

theorem density_measurable : Measurable (density m) := by
  have hh : Measurable (fun z : X × X => twisted m z.1 z.2) := by
    have hm := m.smooth.continuous.measurable
    unfold twisted spatialCharacter
    fun_prop
  have ht : Measurable (transform m) :=
    (hh.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  unfold density spectrum
  fun_prop

theorem density_formula : transform (blend m) p = (density m p : ℂ) :=
  blend_formula m p

end Critical.TwoLoop.Return.FinitePart
end

