import PaperAlignment.CommonDeterminant
import PaperAlignment.CommonMatrixSize
import PaperAlignment.CommonVariance

/-! Clock comparison in the region of positive determinants and variances, as in §3. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRatioUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance commonRatioProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


open TwoLoop.Return

theorem scalar_ratio {x y a b u v R : ℝ} (hK : 0 < K) (hx : 1/K ≤ x) (hy : 1/K ≤ y)
    (hb : |b| ≤ R) (ha : |a-b| ≤ u) (hv : |x-y| ≤ v) :
    |a/(d₀*x) - b/(d₀*y)| ≤ (u*K+R*v*K^2)/d₀ := by
  have hd := d₀_range.1
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hi : x⁻¹ ≤ K := (inv_le_comm₀ hx' hK).mpr (by rwa [← one_div])
  have hj : y⁻¹ ≤ K := (inv_le_comm₀ hy' hK).mpr (by rwa [← one_div])
  have he : a/(d₀*x) - b/(d₀*y) = ((a-b)*x⁻¹ + b*(y-x)*(x⁻¹*y⁻¹))/d₀ := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hd]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hd.le
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hx'),
    abs_of_pos (inv_pos.mpr hy'),abs_sub_comm y,sq]
  exact add_le_add (mul_le_mul ha hi (by positivity) ((abs_nonneg _).trans ha))
    (mul_le_mul (mul_le_mul hb hv (abs_nonneg _) ((abs_nonneg _).trans hb))
      (mul_le_mul hi hj (by positivity) hK.le) (by positivity)
      (mul_nonneg ((abs_nonneg _).trans hb) ((abs_nonneg _).trans hv)))

theorem root_ratio {Q : KineticMatrix} {x y u v R δ : ℝ}
    (hK : 0 < K) (hx : 1/K ≤ x) (hy : 1/K ≤ y) (hd : 0 < δ)
    (hg : ∀ i j, |G i j| ≤ R) (hq : ∀ i j, |Q i j| ≤ R)
    (he : ∀ i j, |G i j - Q i j| ≤ u)
    (hl : δ ≤ Real.sqrt G.det) (hr : 0 ≤ Q.det) (hv : |x-y| ≤ v) :
    |Real.sqrt G.det/(d₀*x) - Real.sqrt Q.det/(d₀*y)| ≤
      ((96*R^3*u/δ)*K+10*R^2*v*K^2)/d₀ :=
  scalar_ratio hK hx hy ((abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (determinant_size hq))
    (determinant_root hg hq he hd hl hr) hv

def measuredClock (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m)
    (i : ℕ) (t : ℝ) (Q : KineticMatrix) :=
  Real.sqrt (measuredMatrix P a i t Q).det / (d₀*measuredVariance P a i t)

theorem measured_clock_exact (s : Gauge W φ m B M) (x : Trajectory.Body) (i : ℕ) (t : ℝ) :
    measuredClock P (s.sample x) i t (Trajectory.Body.G x) = s.observedClock x i t := rfl

def clockPrice (C γ A L c R δ K r M D : ℝ) :=
  ((96*R^3*matrixPrice (price C γ r M D)/δ)*(K*M) +
      10*R^2*variancePrice A L c r M D*(K*M)^2)/d₀

end Comparison
end Critical.Shield.Reset
