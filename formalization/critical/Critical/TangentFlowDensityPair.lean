import Critical.TangentFlowDensity


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowDensityPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

local notation "χ" => compactTorusCharacter 1

/-! Anchored displacement measure of the marked two-slot covariance.
The second displacement is the internal connector. The heat left there
before this representation is one sixteenth of the connector. -/

variable {V : Channels Ω}

def twoWeight (s : ℝ) (p : UnitTorus × UnitTorus × ℂ) :=
  charWeight s p.1 * ‖p.2.2‖

structure PairMeasure (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ)
    (V : Channels Ω) (D : ℝ) : Prop where
  positive : 0 ≤ D
  single : Density (radiusTime t) D (fun k => (disconnected μ a t V k).re)
  double : ∃ (ρ : Measure (UnitTorus × UnitTorus × ℂ)),
    Integrable (twoWeight (radiusTime t)) ρ ∧
    (∫ p, twoWeight (radiusTime t) p ∂ρ) ≤ radiusTime t*D ∧
    ∀ k l, damping (radiusTime t) l * (d2 μ (V k l) (V l k)).re =
      ∫ p, (p.2.2 * χ l p.2.1 * χ k p.1).re ∂ρ

theorem PairMeasure.costs (h : PairMeasure μ a t V D) : PairCosts μ a t V (2048*D) := by
  have ht := pos t
  have hd := h.positive
  refine ⟨by positivity,h.single.stencil ht,fun l => ?_⟩
  obtain ⟨ρ,hi,hb,he⟩ := h.double
  have hm : Measurable (fun p : UnitTorus × UnitTorus × ℂ => p.2.2 * χ l p.2.1) :=
    (continuous_snd.snd.mul ((χ_cont l).comp continuous_snd.fst)).measurable
  have hv : (fun p : UnitTorus × UnitTorus × ℂ => charWeight (radiusTime t) p.1 *
      ‖p.2.2 * χ l p.2.1‖) = twoWeight (radiusTime t) := by
    funext p
    rw [twoWeight,norm_mul,compactTorusCharacter_norm,mul_one]
  rw [mul_assoc]
  refine Density.stencil (Density.of_kernel ρ Prod.fst _ measurable_fst hm
    (by rw [hv];exact hi) ?_ (fun k => he k l)) ht
  rw [hv]
  refine hb.trans ?_
  rw [mul_comm (radiusTime t) D]
  exact mul_le_mul_of_nonneg_left (warm_small ht.le l) hd

end Critical.Tangent.Cubic
