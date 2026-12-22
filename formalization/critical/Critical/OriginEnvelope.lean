import Critical.OriginChange

/-! Absolute majorants for varying contractions, uniform over the
choice of the finite set of retained frequencies. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 290000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i j : Cutoff}
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q : ℝ}
open Ward
open Wick


namespace Wick
local notation "Freq" => (Fin 4 → ℤ)
variable {Y : Type*} {s : Finset Y} {h L M D : ℝ} {w : Freq → ℝ}


structure Envelope (φ : UnitTorusMollifier) (i j : Cutoff) (h M : ℝ) (w : Freq → ℝ) : Prop where
  regular : Summable w
  large : 1 ≤ M
  first : ∀ k, covariance φ i.ε k ≤ w k
  second : ∀ k, covariance φ j.ε k ≤ w k
  step : ∀ k, |covariance φ i.ε k - covariance φ j.ε k| ≤ |h| *w k
  uniform : ∀ k, |covariance φ i.ε k - covariance φ j.ε k| ≤ |h| *M

namespace Envelope
variable (p : Envelope φ i j h M w)
include p

theorem pos (k : Freq) : 0 ≤ w k := (covariance_nn φ i.ε k).trans (p.first k)

theorem left (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (k l : Freq) :
    ‖rawCov φ W i k l‖ ≤ w k :=
  (raw_bound _ _ _ _ _).trans (p.first k)

theorem right (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (k l : Freq) :
    ‖rawCov φ W j k l‖ ≤ w k :=
  (raw_bound _ _ _ _ _).trans (p.second k)

theorem diff (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (k l : Freq) :
    ‖rawCov φ W i k l - rawCov φ W j k l‖ ≤ |h| *w k ∧
    ‖rawCov φ W i k l - rawCov φ W j k l‖ ≤ |h| *M := by
  by_cases hk : k+l = 0
  · have he : l = -k := eq_neg_of_add_eq_zero_left (by rw [add_comm];exact hk)
    subst l
    have hc (t : Cutoff) : rawCov φ W t k (-k) = rawCov φ W t (-k) k := by
      unfold rawCov
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    rw [hc i,hc j,diagonal_noise,diagonal_noise,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact ⟨p.step k,p.uniform k⟩
  rw [raw_zero φ W i k l hk,raw_zero φ W j k l hk,sub_zero,norm_zero]
  exact ⟨mul_nonneg (abs_nonneg _) (p.pos _),mul_nonneg (abs_nonneg _) (zero_le_one.trans p.large)⟩

end Envelope

end Wick

end Critical.Trajectory.FirstContact.Outer
