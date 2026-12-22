import PaperAlignment.CommonPhiPrefixTail
import PaperAlignment.CommonPhiRadiusFault

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPrefixPhaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix


open PhiPlane Micro



variable {R D B₀ : ℝ} {M j : ℕ}
open Alarm

variable (hg : ∀ l k, M' l k = M' k l)
include hg in
theorem prefix_value (z : Space Ω) :
    (η₀).phase 0 z = -initialEffectivePotential B i.strength i.ε (c-1)
      (Resampling.field φ (Seed.copy W 0) i z) := by
  obtain ⟨hi,hc,_⟩ := center_data u hg
  unfold PhiPlane.phase PhiPlane.stage
  rw [(η₀).toPosition.phiIdentify u.interior.allowed (neg_neg _) rfl u.matrix]
  change u.interior.allowed.base.V z = _
  rw [Allowed.base,Seed.potential,hi,hc]

private theorem prefix_equal {z : Space Ω} (hB : 0 ≤ B₀) (hB' : B₀ ≤ B)
    (hz : z ∉ changed φ (Seed.copy W 0) B₀ i) :
    initialEffectivePotential B i.strength i.ε (c-1) (Resampling.field φ (Seed.copy W 0) i z) =
    initialEffectivePotential B₀ i.strength i.ε (c-1) (Resampling.field φ (Seed.copy W 0) i z) := by
  let Y := Resampling.field φ (Seed.copy W 0) i z
  have he : clampedPotential B₀ i.strength i.ε Y = rawPotential i.strength i.ε Y := not_ne_iff.mp hz
  have he' : clampedPotential B i.strength i.ε Y = rawPotential i.strength i.ε Y := by
    refine (clampedPotential_eq_iff (hB.trans hB') _).mpr ?_
    intro x
    exact ((clampedPotential_eq_iff hB _).mp he x).trans
      (div_le_div_of_nonneg_right hB' (sq_nonneg _))
  unfold initialEffectivePotential
  rw [he'.trans he.symm]

include hg in
theorem prefix_small {z : Space Ω} {t : ℝ} (hC : 0 ≤ Cₘ) (hR : 0 < R)
    (hm : |c-1| ≤ Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2)
    (hB : 0 ≤ B₀) (hB' : B₀ ≤ B)
    (hz : z ∉ changed φ (Seed.copy W 0) B₀ i)
    (ht : t ≤ R*i.ε^2) :
    t * ‖(η₀).phase 0 z‖ ≤ R*(B₀+Cₘ) := by
  rw [u.prefix_value hg,prefix_equal hB hB' hz,norm_neg]
  have hc : |c-1| ≤ Cₘ/i.ε^2 := by
    have hu : (coupling i.strength i.ε)^2 ≤ 1 := by
      apply le_of_mul_le_mul_right _ a.pos
      rw [one_mul]
      exact u.coupling_bound.trans (by linarith only [a.large])
    refine hm.trans ?_
    rw [inv_pow,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hu) (by positivity)
  have he : ‖initialEffectivePotential B₀ i.strength i.ε (c-1)
      (Resampling.field φ (Seed.copy W 0) i z)‖ ≤ B₀/i.ε^2 + |c-1| :=
    initialEffectivePotential_norm_le hB _ _ _
  have hp := sq_pos_of_pos i.positive
  refine (mul_le_mul ht (he.trans (add_le_add le_rfl hc)) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [←add_div,mul_assoc,mul_div_cancel₀ _ hp.ne']


include hg in
theorem prefix_agree (b : Bank) (hb : m.probes = b.tests) (hH : 4 ≤ m.H)
    (hδ : 6*(10*q.setup.δ) ≤ 1/4) (hB : 0 ≤ B₀) (hB' : B₀ ≤ B)
    (hC : 0 ≤ Cₘ) (hm : |c-1| ≤ Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2)
    (hR : 0 < R) (hR' : R*(B₀+Cₘ) ≤ 1/4)
    (hj : j ≤ a.grid.k) (ht : a.grid.t j ≤ R*i.ε^2)
    (y : ℕ → Ω) (hy : y ∉ badSeed W φ B₀ i) :
    (η₀).phase j (restore W y) = (η₀).phase 0 (restore W y) :=
  (η₀).quiet_phase (restore W y) b hb hH hδ hj
    ((u.prefix_small hg (z:=restore W y) hC hR hm hB hB' hy ht).trans hR')

end AnchorSite
end Critical.Shield.Prescribed
