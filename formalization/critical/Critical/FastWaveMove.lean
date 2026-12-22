import Critical.FastWaveRead

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastWaveMoveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastWaveMoveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

def symbolTest (k : I) : Coordinates.Kinetic →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun x => metricSymbol x k
       map_add' := by
         intro u v
         simp only [metricSymbol,Modes.matrixForm,Matrix.of_apply,Pi.add_apply,add_mul,
           mul_add,Finset.sum_add_distrib]
       map_smul' := by
         intro c u
         simp only [metricSymbol,Modes.matrixForm,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,
           RingHom.id_apply,Finset.mul_sum,mul_assoc] } : Coordinates.Kinetic →ₗ[ℝ] ℝ)
    (4*frequency k)
    (fun x => by
      change ‖metricSymbol x k‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (symbol_cost x k).trans_eq (by ring))

namespace Secure
variable (h : Secure d t a M) (g : Frame d x)
include h g

theorem read_residual (k : I) (z : Ω) :
    residual d t x a k z = ordinary d t a k z + metricSymbol (x-a) k := by
  rw [h.read_wave g,sub_add_cancel]

theorem mean_residual (μ : Measure Ω) [IsProbabilityMeasure μ] :
    mean μ (residual d t x a) = mean μ (ordinary d t a) + metricSymbol (x-a) := by
  funext k
  rw [mean,Pi.add_apply,mean]
  simp_rw [h.read_residual g]
  rw [integral_add ((h.ordinary_mem k).integrable one_le_two) (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul]

theorem kinetic_residual (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℝ) :
    (reading μ N t d a).2 = x+ten (mean μ (residual d t x a)) := by
  rw [h.mean_residual g μ,ten_add,cancels]
  change a+ten (mean μ (ordinary d t a)) = _
  abel

end Secure

variable {b : ℝ → Modes.Sample Ω} {U : ℝ → Coordinates.Kinetic} {r : ℝ}

theorem residual_deriv (he : ∀ᶠ u in 𝓝 r, Frame (b u) (U u) ∧ Secure (b u) t a M)
    (hx : HasDerivAt U L r)
    (hr : HasDerivAt (fun u => reaction (b u) t a z) (P z) r) (k : I) :
    HasDerivAt (fun u => residual (b u) t (U u) a k z)
      (tangentEntry (b r) t a P a k z + metricSymbol L k) r := by
  have hh := ((((entry_deriv (torusOperatorMode 1 k) hr).const_mul
      ((refSum t a k)^2)).sub_const (refSum t a k)).add
        ((symbolTest k).hasFDerivAt.comp_hasDerivAt r (hx.sub_const a)))
  rw [tangentEntry,moved_self]
  exact hh.congr_of_eventuallyEq (he.mono fun u h => h.2.read_residual h.1 k z)

def residualMark (b : ℝ → Modes.Sample Ω) (t : ℝ) (U : ℝ → Coordinates.Kinetic)
    (a : Coordinates.Kinetic) (r : ℝ) (k : I) (z : Ω) :=
  deriv (fun u => residual (b u) t (U u) a k z) r

theorem mean_mark (he : ∀ᶠ u in 𝓝 r, Frame (b u) (U u) ∧ Secure (b u) t a M)
    (hs : Safe (b r) t a M) (hp : Mark P) (hx : HasDerivAt U L r)
    (hr : ∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (b u) t a z) (P z) r) :
    mean μ (residualMark b t U a r) =
      mean μ (tangentEntry (b r) t a P a) + metricSymbol L := by
  funext k
  rw [mean,Pi.add_apply,mean]
  have hi := (hs.tangent_mem (μ := μ) hp k).integrable one_le_two
  refine (integral_congr_ae (g := fun z => tangentEntry (b r) t a P a k z +
    metricSymbol L k) ?_).trans ?_
  · filter_upwards [hr] with z hz
    exact (residual_deriv he hx hz k).deriv
  rw [integral_add hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]

end Critical.LinearFlow.Meter

