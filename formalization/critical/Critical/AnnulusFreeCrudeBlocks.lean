import Critical.AnnulusFreeCrudeJump
import Critical.AnnulusFreeGradientNormalPulse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeBlocksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance crudeBlocksSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudeBlocksBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}

/-- The sum is over cells at the observation scale. Capped majorants avoid
a measurability assumption on the perturbation before the restriction. -/
theorem LocalJump.capped (hd : d ≠ 0) (hG : 0 ≤ G)
    (hh : ∀ᵐ z ∂μ, h.LocalJump n k z a κ r G) (p : Atom)
    (I : Finset ι) (x : ι → UnitTorus) (U : ι → (ℕ → Ω) → Directions n)
    (u : (ℕ → Ω) → Directions n)
    (hu : ∀ᵐ z ∂μ, ∑ j ∈ I, U j z = u z)
    (hs : ∀ᵐ z ∂μ, ∀ j ∈ I, ∀ i, Supported (U j z i) (closedBall (x j) (2*r)))
    (hb : ∀ j ∈ I, Capped μ d (U j) Y) :
    Capped μ d (fun z => Reading.jump a z (h.jointRate (coord n) k z (u z)) p)
      (G * ((∑ j ∈ I, Real.exp (-κ*(dist (x j) p.1/r))) * Y)) := by
  classical
  let c (j : ι) := Real.exp (-κ*(dist (x j) p.1/r))
  have hc (j) : 0 ≤ c j := (Real.exp_pos _).le
  have he : ∀ j ∈ I, ∃ f : (ℕ → Ω) → ℝ, Bound μ d f Y ∧
      ∀ᵐ z ∂μ, ‖U j z‖ ≤ f z := hb
  choose! f hf hmaj using he
  have hf' (j) (hj : j ∈ I) : Bound μ d (fun z => c j * f j z) (c j * Y) := by
    simpa only [Real.norm_of_nonneg (hc j)] using (hf j hj).scale (c j)
  have hc' := (Bound.sum (C:=fun j => c j * Y) (T:=fun j z => c j * f j z) hd I hf').scale G
  rw [Real.norm_of_nonneg hG,←Finset.sum_mul] at hc'
  refine ⟨_,hc',?_⟩
  filter_upwards [hh,hu,hs,(ae_ball_iff I.countable_toSet).mpr hmaj] with z h₁ h₂ h₃ h₄
  exact (h₁.parts p I x (fun j => U j z) (u z) h₂ h₃).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (h₄ j hj) (hc j)) hG)

local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)

/-- In terminal coordinates one may use the normalized heat line directly. -/
theorem capped_heatLine (p : Atom) (u : (ℕ → Ω) → D₁)
    (hb : Capped μ d (fun z => Reading.jump a z (h.jointRate (π₁) k z (u z)) p) Y) :
    Capped μ d (fun z => ((a.S^3:ℝ):ℂ) * h.heatLine a k z (normalPulse a) p (u z)) Y := by
  refine hb.major (.of_forall fun z => ?_)
  rw [h.jump_heatLine, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg a.positive.le 3)]

end Room
end Gauge
end Critical.Shield.Method.Vary
