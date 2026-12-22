import PaperAlignment.ShapeChordPolySigns
import PaperAlignment.ShapeChordPolyCross
import PaperAlignment.ShapeChordPolyMeasure
import PaperAlignment.ShapeChordPolyGains

/-! The exact full-field calculation absorbs the physical reading
errors, in the mass-centered direction. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual.Touch
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 420000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open Born Shield.Alarm ProbabilityTheory
open Critical.Shield.Method.Vary.Gauge.Shot
local instance chordPolyBridgeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Set RealAxis.HeatSymbol Shield.Alarm.Mass
open Critical.Shape (sample_segment shapeNoise)
open TwoLoop.Return.FinitePart
open Critical.Shield.Method.Vary.ShapeGauges
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  (g c a : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {Q : KineticMatrix}
  (hQ : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q hQ)
local notation "μ" => (P : Measure Ω)
local notation "k₀" => y.a.shortGreen y.s
local notation "ρ" => segment φ ψ t ht
local notation "d₀" => freeNoise (ρ) W i g
local notation "d₁" => freeNoise φ W i g
local notation "d₂" => freeNoise ψ W i g
local notation "series₀" => Critical.Shield.Method.Vary.ShapeGauges.Six.series φ ψ W i hQ y.S g
  (c-t*(a/y.S)) (a/y.S)

open Trajectory (centeredRead)
open Tangent.Origin
local notation "D₀" => shapeTrial (ρ) φ ψ W i y g c a
local notation "X₀" => diagValue (ρ) W i hQ y.S g (g^2) c 0
local notation "M₀" => Six.mass φ ψ W i hQ y.S g (c-t*(a/y.S)) (a/y.S)
local notation "V₀" => Six.variance φ ψ W i hQ y.S g (c-t*(a/y.S)) (a/y.S)
local notation "F₀" => shapeFull φ ψ W i y g a

include hy in
theorem field_compare {X U : Ω → ℝ} {x ℓ : ℝ}
    (hx : 100 ≤ x) (hi : 1 ≤ ℓ) (hu : ℓ ≤ x^2)
    (hg : 0 < g) (hq : g^2*x^100 ≤ 64) (hl : 1 ≤ 2*g*x^50) (ha : |a| ≤ x^(-79:ℤ))
    (hX : SquareBound μ X (2*g))
    (hY : SquareBound μ (fun z => (X z:ℂ)-centeredRead P (X₀) z) (x*(g*ℓ^2)^4/16))
    (hU : Integrable U μ) (hI : Integrable (fun z => X z*U z) μ)
    (hM : ∫ z, U z ∂μ = 0)
    (h₁ : SourceFee (ρ) φ W i y g c x (g*ℓ^2))
    (h₂ : SourceFee (ρ) ψ W i y g c x (g*ℓ^2))
    (hF : Measurable (F₀) → Receipt P y.S (10*x^(-190:ℤ)) (fun z => (F₀) z-(U z:ℂ))) :
    |Six.rate (M₀) t| ≤ g^2 ∧ |2*(∫ z, X z*U z ∂μ)-Six.rate (V₀) t| ≤ (g^2)^2 := by
  obtain ⟨hα,hs,hh⟩ := Six.powers hx hi hu hg hq hl
  obtain ⟨h₃,h₄,h₅⟩ := Six.tariff hx hg hα hs ha
  obtain ⟨h₆,h₇⟩ := Six.paid_cross hx hg (hα.trans hs) hh
  obtain ⟨h₈,h₉,h₁₀⟩ := signed_fee (ρ) φ ψ W i y g c a _ _ hg h₁ h₂
  obtain ⟨hD,h₁₁,h₁₂⟩ := field_moments φ ψ W i y g c a ht hQ hy
  have hr : Receipt P y.S (x^(-166:ℤ)) (fun z => (D₀) z-(U z:ℂ)) := by
    refine (((hF h₉).less h₈ y.positive.le).weaken
      ((add_comm _ _).le.trans h₅)).same ?_
    exact .of_forall fun z => by abel
  obtain ⟨hr₁,hr₂⟩ := mean_compare hr hD hU y.positive.le hM
  rw [h₁₁,h₁₂]
  refine ⟨hr₁.trans h₇,?_⟩
  have h₀ : Integrable (X₀) μ := (raw_dominated (ρ) W i hQ y.positive g (g^2) c).int
  exact (inner_compare hX (hY.relax h₃) (h₁₀.relax h₄) hr₂ hI
    (h₀.sub (integrable_const _)) (hD.sub (integrable_const _))).trans h₆

end Critical.Trajectory.FirstContact.Outer.Residual.Touch
end