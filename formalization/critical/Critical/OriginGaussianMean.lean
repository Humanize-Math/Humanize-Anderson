import Critical.OriginGaussianJet

/-! Gaussian terms of the directional measurement at a fixed heat time.
The two contractions refer to the uncut underlying noise even when
the actual sample contains earlier mask insertions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMeanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc
open TwoLoop.Return.Difference Gaussian
local notation "η₀" => noiseJet s.surface h.indexScale

def velocityNoise (v : Input) (z : ℕ → Ω) : Field :=
  v.2.1.2.1 • h.noise z + (-v.1*w.2.1.2.1) • (η₀) z

theorem rawJet_eq (v : Input) (z : ℕ → Ω) :
    h.rawJet v s.surface z = retain (velocityNoise h v z) := by
  have he : (h.indexScale:ℝ) = Real.exp w.1 := by
    change h.data.i.ε = _
    rw [Room.data,record_scale,neg_neg]
  simp only [Room.rawJet,velocityNoise,noiseJet,map_add,map_smul,he,smul_smul]
  congr 2
  ring

theorem linear_eq (v : Input) (k : I) (z : ℕ → Ω) :
    linearAt h v k z = v.2.1.2.1*Gaussian.linear k (h.noise z) +
      (-v.1*w.2.1.2.1)*Gaussian.linear k ((η₀) z) := by
  rw [linearAt,Room.roughJet,rawJet_eq,map_neg,neg_neg]
  change Gaussian.linear k (velocityNoise h v z) = _
  rw [velocityNoise,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem quadratic_eq (v : Input) (k : I) (z : ℕ → Ω) :
    p.quadraticAt h v k z =
      (2*w.2.1.2.1*v.2.1.2.1)*bilinear (c₀) k (h.noise z) (h.noise z) +
      (-v.1*w.2.1.2.1^2)*(bilinear (c₀) k ((η₀) z) (h.noise z) +
        bilinear (c₀) k (h.noise z) ((η₀) z)) := by
  rw [quadraticAt,Room.roughAt,Room.roughJet,rawJet_eq,Room.raw,← map_smul,mixed_eq]
  simp only [velocityNoise,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem linear_mean (hi : Real.exp (-(A+2)) < h.data.i.ε) (v : Input) (k : I) :
    Integrable (linearAt h v k) ν₀ ∧ (∫ z, linearAt h v k z ∂ν₀) = 0 := by
  have hf := linear_sample φ (Seed.copy W 0) h.data.i k
  have hd := slope_noise_mean φ (Seed.copy W 0) h.data.i (Real.exp_pos _)
    s.surface_coupled h.indexScale rfl hi k
  dsimp only at hf hd
  rw [show linearAt h v k = _ from funext (linear_eq h v k)]
  refine ⟨(hf.1.const_mul _).add (hd.1.const_mul _),?_⟩
  simp only [Room.noise]
  rw [integral_add (hf.1.const_mul _) (hd.1.const_mul _),integral_const_mul,
    integral_const_mul,hf.2,hd.2,mul_zero,mul_zero,add_zero]

theorem quadratic_mean (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0) (v : Input) (k : I) :
    Integrable (p.quadraticAt h v k) ν₀ ∧ (∫ z, p.quadraticAt h v k z ∂ν₀) =
      (2*w.2.1.2.1*v.2.1.2.1)*shifted φ h.data.i.ε (c₀).S h.data.G k +
      (-v.1*w.2.1.2.1^2)*mode φ h.data.i.ε (c₀).S h.data.G 1 0 k := by
  have hQ : ∀ l, (c₀).a.ω l = matrixSymbol h.data.G l := fun _ => rfl
  have hf := energy_mean (c₀) φ (Seed.copy W 0) h.data.i k hQ
  have hd := slope_energy_mean (c₀) φ (Seed.copy W 0) h.data.i (Real.exp_pos _)
    s.surface_coupled h.indexScale rfl hi k hQ hm
  dsimp only at hf hd
  rw [show p.quadraticAt h v k = _ from funext (p.quadratic_eq h v k)]
  refine ⟨(hf.1.const_mul _).add (hd.1.const_mul _),?_⟩
  simp only [Room.noise]
  rw [integral_add (hf.1.const_mul _) (hd.1.const_mul _),integral_const_mul,
    integral_const_mul,hf.2,hd.2]

end Shot
end Gauge
end Critical.Shield.Method.Vary
