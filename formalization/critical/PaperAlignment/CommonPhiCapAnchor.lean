import PaperAlignment.CommonPhiCapBox

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapAnchorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def chart : PhiInputs a p.matrix :=
  ⟨input i.length x,p.interior.phi_neighborhood p.lower p.upper p.matrix⟩

theorem chart_capped (A : ℝ) :
    p.chart ∈ PhiInputs.capped A ↔ p.peakCap ≤ A*x.2.1^2 := by
  constructor
  · intro h
    obtain ⟨j,hj,t,ht,he⟩ := p.capRange_mem.mp p.peakCap_mem
    rw [← he]
    exact h j hj t ht
  exact fun h _ hj t ht => (p.below_peak hj t ht).trans h

theorem chart_strict (A : ℝ) :
    p.chart ∈ PhiInputs.strict A ↔ p.peakCap < A*x.2.1^2 :=
  (p.strict_cap_iff A).symm

theorem chart_ratio (h : x.2.1 = coupling i.strength i.ε) :
    PhiInputs.ratio p.chart = i.y * Real.sqrt Gₐ.det / i.length - 1 := by
  change 1/(coefficient Gₐ * (- -i.length) * x.2.1^2) - 1 = _
  rw [h,neg_neg,coefficient,TwoLoop.Return.d₀,Cutoff.y]
  change 1 / (1/(2*Real.pi^2)/Real.sqrt Gₐ.det * i.length *
      (i.strength/Real.sqrt i.length)^2) - 1 = _
  rw [div_pow,Real.sq_sqrt i.length_pos.le]
  by_cases hh : Real.sqrt Gₐ.det = 0
  · simp [hh]
  have hr := i.length_pos
  have hs := i.coupling_pos
  have hpi := Real.pi_pos
  field_simp
  ring

theorem chart_separation (k l : Fin 4) :
    PhiInputs.separation k l p.chart = |G x k l - Gₐ k l| := rfl

theorem chart_core (A x₀ : ℝ) (h : x.2.1 = coupling i.strength i.ε) :
    p.chart ∈ PhiInputs.core A x₀ ↔
      (p.peakCap ≤ 3*A/4*x.2.1^2 ∧ |i.y * Real.sqrt Gₐ.det/i.length-1| ≤ 3*x₀/4) ∧
        ∀ k l, |G x k l - Gₐ k l| ≤ (n^4)⁻¹/2 := by
  simp only [PhiInputs.core,Set.mem_inter_iff,Set.mem_setOf_eq,p.chart_capped,
    p.chart_ratio h,p.chart_separation]

theorem chart_room (A x₀ : ℝ) (h : x.2.1 = coupling i.strength i.ε) :
    p.chart ∈ PhiInputs.room A x₀ ↔
      (p.peakCap < A*x.2.1^2 ∧ |i.y * Real.sqrt Gₐ.det/i.length-1| < x₀) ∧
        ∀ k l, |G x k l - Gₐ k l| < (n^4)⁻¹ := by
  simp only [PhiInputs.room,Set.mem_inter_iff,Set.mem_setOf_eq,p.chart_strict,
    p.chart_ratio h,p.chart_separation]

end AnchorSite
end Critical.Shield.Prescribed
