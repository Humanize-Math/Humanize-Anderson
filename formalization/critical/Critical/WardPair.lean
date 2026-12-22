import Critical.WardSupport
import Critical.LoopWick
import Critical.LoopCovariance

/-! Any two disjoint pairings that determine the four summation
indices provide a bound. The remaining pairing costs at most one. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardPairProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward

namespace Wick
variable {Y : Type*}

theorem raw_bound (j : I) : ‖rawCov φ W i k j‖ ≤ covariance φ i.ε k := by
  by_cases h : k+j = 0
  · have hh : j = -k := eq_neg_of_add_eq_zero_left (by rw [add_comm];exact h)
    subst j
    have hc : rawCov φ W i k (-k) = rawCov φ W i (-k) k := by
      unfold rawCov
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    rw [hc,diagonal_noise,Complex.norm_real,Real.norm_of_nonneg (covariance_nn _ _ _)]
  rw [raw_zero φ W i k j h,norm_zero]
  exact covariance_nn _ _ _

theorem pair_recover {u v w z : I} (hu : rawCov φ W i u v ≠ 0)
    (hw : rawCov φ W i w z ≠ 0) (he : u=w) : v=z := by
  have hx : u+v=0 := Classical.byContradiction fun h => hu (raw_zero φ W i u v h)
  have hy : w+z=0 := Classical.byContradiction fun h => hw (raw_zero φ W i w z h)
  exact add_left_cancel (hx.trans (he.symm ▸ hy.symm : 0 = u+z))

theorem pair_cost (hs : Summable (covariance φ i.ε)) (s : Finset Y)
    (a b c d e f : Y → I)
    (hi : ∀ p q, a p = a q → b p = b q → c p = c q → d p = d q → p = q) :
    Cost s (fun v => rawCov φ W i (a v) (b v) * rawCov φ W i (c v) (d v) *
      rawCov φ W i (e v) (f v)) ((∑' k, covariance φ i.ε k)^2) := by
  refine support_bound hs (covariance_nn _ _) a c ?_ ?_
  · intro v
    rw [norm_mul,norm_mul]
    have hh : ‖rawCov φ W i (e v) (f v)‖ ≤ 1 :=
      (raw_bound _ _ _ _ _).trans (spectrum_range _ _).2
    exact (mul_le_of_le_one_right (by positivity) hh).trans
      (mul_le_mul (raw_bound _ _ _ _ _) (raw_bound _ _ _ _ _)
        (norm_nonneg _) (covariance_nn _ _ _))
  intro p q hp hq ha hc
  obtain ⟨hp',hp''⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1
  obtain ⟨hq',hq''⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hq).1
  exact hi p q ha (pair_recover φ W i hp' hq' ha) hc (pair_recover φ W i hp'' hq'' hc)

end Wick
end Critical.Trajectory.FirstContact.Outer
