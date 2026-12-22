import Critical.AverageStep
import Critical.AverageOutside
import Critical.AverageScalar

/-! Local resolvent averaging with a fixed approximation to the
reference correction. No projection is chosen at the displaced point. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

def budget (D h n g d : ℝ) :=
  4*(2*(2*D+1)) + h⁻¹*(2*(d^2 * (4*(4*Real.pi*Real.exp 5*n/g))))

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) (A : RealAxis.HeatSymbol)
  {g t σ n h D : ℝ} {U K : UnitTorusOperator}

private theorem small {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) h)
    (ht : 0 < t) (hg : 0 < g) (hd : 0 ≤ D) (he : h*g*D ≤ 1/8) :
    ‖(x:ℂ)*(g/t:ℝ)‖*(D*t) ≤ 1/8 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.1,Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hg.le ht.le)]
  rw [show x*(g/t)*(D*t) = x*g*D by field_simp; ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx.2 hg.le) hd).trans he

theorem projected (S : Submodule ℂ UnitTorusL2) [FiniteDimensional ℂ S]
    (hp : ‖P‖ ≤ 1) (ht : 0 < t) (hg : 0 < g) (hg₁ : g ≤ 1)
    (hs : 0 < σ) (hn : 1 < n) (hb : t⁻¹*σ⁻¹ ≤ Real.exp (5*n))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hd : 0 ≤ D) (he : h*g*D ≤ 1/8)
    (hi : IsDomainInverse (ref b ω A t) U) (hu : ‖U‖ ≤ D*t)
    (hk : ‖P*U*Screen.corr A t-K‖ ≤ t*σ) (hr : ∀ f, K f ∈ S) :
    h⁻¹*(∫ x in Set.Icc (0:ℝ) h, ‖test b ω P g t σ x‖) ≤
      budget D h n g (Module.finrank ℂ S) := by
  have ha := div_pos hg ht
  have hv : ‖Complex.I*(σ:ℂ)‖ ≤ σ := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  refine Average.total S (H := 2*(2*D+1)) (scalar_average b ω P hg hg₁ ht hs hp hn hb)
    (test_continuous b ω P hg ht hs) hh hh₁ ?_ ?_
  · intro x hx
    exact outside S hp hs ht hu (spec b ω P ha hs (Complex.ofReal_im x).ge).2 hv
      (small hx ht hg hd he) hk hr (steps b ω P A ha hs (Complex.ofReal_im x).ge hi).1
  · intro x hx
    exact outside_right S hp hs ht hu (spec b ω P ha hs (Complex.ofReal_im x).ge).2 hv
      (small hx ht hg hd he) hk hr (ref_self b ω A hi) (corr_self A _)
      (steps b ω P A ha hs (Complex.ofReal_im x).ge hi).2

end Critical.LocalAverage
