import PaperAlignment.ShapeChordRows
import Critical.OriginJetResponse

/-! Polarization of the signed Born term in the field of a fixed profile. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolarOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
open Gauge.Shot (factor_response waveAt testingAt deltaC)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open TwoLoop.Physical (obs)
open Outer.Start
open scoped ENNReal

open TwoLoop.Physical Outer.Modulation
local notation "H" => UnitTorusL2
local notation "D₀" => h.shapeJet φ ψ 0 1

open Gauge.Gaussian
open Critical.Shape (sample_segment shapeNoise)
local notation "ε₀" => h.data.i.ε
local notation "𝒘" => Seed.copy W 0
local notation "ρ" => segment φ ψ r₀.val r₀.property
local notation "ℬ" => bilinear (c₀)

theorem bilinear_reciprocity (k : I) (f g : Field) :
    (ℬ) k f g = (ℬ) k g f := by
  rw [bilinear_eq,bilinear_eq,← (c₀).a.sym_short,← inner_conj_symm,Complex.conj_re]

theorem fresh_bilinear (η : UnitTorusMollifier) (k : I) (z : ℕ → Ω) :
    p.bornQuad h η k z =
      h.data.g^2*(ℬ) k (η.sample (𝒘) (ε₀) z) ((ρ).sample (𝒘) (ε₀) z) := by
  rw [Gauge.Shot.bornQuad,h.fresh_symm,← inner_conj_symm,Complex.conj_re,bilinear_eq,
    retain_sample,retain_sample]
  simp only [Room.fresh,Outer.freeNoise,ContinuousLinearMap.smul_apply,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul]
  rw [sq h.data.g,mul_assoc]
  rfl

def middle (φ ψ : UnitTorusMollifier) := segment φ ψ (1/2) (by constructor <;> norm_num)

def squareProbe (η : UnitTorusMollifier) (k : I) (z : ℕ → Ω) :=
  (ℬ) k (η.sample (𝒘) (ε₀) z) (η.sample (𝒘) (ε₀) z)

theorem born_polarization (k : I) :
    ∀ᵐ z ∂ν₀, 2*(p.bornQuad h ψ k z - p.bornQuad h φ k z) =
      h.data.g^2 * ((4*r₀.val-1)*squareProbe p h ψ k z +
      (4*r₀.val-3)*squareProbe p h φ k z +
      4*(1-2*r₀.val)*squareProbe p h (middle φ ψ) k z) := by
  have ht : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  filter_upwards [sample_segment φ ψ h.data.i.positive r₀.property (𝒘),
    sample_segment φ ψ h.data.i.positive ht (𝒘)] with z hz hm
  rw [fresh_bilinear p h ψ k z,fresh_bilinear p h φ k z,hz]
  unfold squareProbe middle
  rw [hm]
  simp only [shapeNoise,map_add,map_smul,map_sub,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [bilinear_reciprocity p h k (ψ.sample (𝒘) (ε₀) z) (φ.sample (𝒘) (ε₀) z)]
  ring

end ShapeGauges
end Critical.Shield.Method.Vary
end