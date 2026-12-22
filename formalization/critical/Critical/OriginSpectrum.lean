import Critical.OriginGaussianMean

/-! Exact error identity for the spectrum measured on the safe set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originSpectrumInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def mainAt (v : Input) (k : I) (z : ℕ → Ω) :=
  diagonalPart v.2.1 v.2.1.1 k + linearAt h v k z + p.quadraticAt h v k z

def errorAt (v : Input) (k : I) :=
  (∫ z in h.safe (k₀), p.residualAt h v k z ∂ν₀) -
    ∫ z in (h.safe (k₀))ᶜ, p.mainAt h v k z ∂ν₀

theorem main_mean (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0) (v : Input) (k : I) :
    Integrable (p.mainAt h v k) ν₀ ∧ (∫ z, p.mainAt h v k z ∂ν₀) =
      diagonalPart v.2.1 v.2.1.1 k +
      (2*w.2.1.2.1*v.2.1.2.1)*shifted φ h.data.i.ε (c₀).S h.data.G k +
      (-v.1*w.2.1.2.1^2)*mode φ h.data.i.ε (c₀).S h.data.G 1 0 k := by
  obtain ⟨hl,hl'⟩ := linear_mean h hi v k
  obtain ⟨hq,hq'⟩ := p.quadratic_mean h hi hm v k
  refine ⟨((integrable_const _).add hl).add hq,?_⟩
  unfold mainAt
  have hc : Integrable (fun _ : ℕ → Ω => diagonalPart v.2.1 v.2.1.1 k) ν₀ := integrable_const _
  have he : Integrable (fun z => diagonalPart v.2.1 v.2.1.1 k + linearAt h v k z) ν₀ := hc.add hl
  rw [integral_add he hq,integral_add hc hl,
    hl',hq',integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,add_zero,add_assoc]

theorem residual_int (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0) (v : Input) (k : I) :
    IntegrableOn (p.residualAt h v k) (h.safe (k₀)) ν₀ := by
  have hh := (p.response_int h hw v k).sub (p.main_mean h hi hm v k).1.integrableOn
  exact hh.congr (.of_forall fun z => add_sub_cancel_left _ _)

theorem spectrum_mean (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0)
    (hg : 0 < w.2.1.2.1) (σ : ℝ) (x : Velocity MatrixData) (k : I) :
    p.spectrum h hw σ x k =
      bowl (tensor x.2.2.2) k - x.2.1/σ^2 +
      x.2.2.1*shifted φ h.data.i.ε (c₀).S h.data.G k +
      (x.1*w.2.1.2.1^2)*mode φ h.data.i.ε (c₀).S h.data.G 1 0 k +
      p.errorAt h (forward σ w.2.1.2.1 x) k := by
  let v := forward σ w.2.1.2.1 x
  obtain ⟨hh,hj⟩ := p.main_mean h hi hm v k
  have he := integral_add_compl (h.safe_meas p.bound) hh
  rw [hj] at he
  have hs : (∫ z in h.safe (k₀), p.mainAt h v k z ∂ν₀) =
      _ - (∫ z in (h.safe (k₀))ᶜ, p.mainAt h v k z ∂ν₀) :=
    eq_sub_of_add_eq he
  rw [spectrum_expansion]
  change (∫ z in h.safe (k₀), p.mainAt h v k z + p.residualAt h v k z ∂ν₀) = _
  rw [integral_add hh.integrableOn (p.residual_int h hw hi hm v k),hs,errorAt,
    show 2*w.2.1.2.1*v.2.1.2.1 = x.2.2.1 by
      exact mul_div_cancel₀ _ (mul_pos two_pos hg).ne',
    show -v.1 = x.1 from neg_neg _,
    show diagonalPart v.2.1 v.2.1.1 k = bowl (tensor x.2.2.2) k - x.2.1/σ^2 from rfl]
  unfold v
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
