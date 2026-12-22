import Critical.OriginTouchZero

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchActualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchActualTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

theorem stalk_core (ψ : UnitTorusMollifier) (z : ℕ → Ω) :
    p.freshQuad h ψ 0 z =
      (core (Seed.copy W 0) h.data.i (c₀) ψ h.data.g unitVector unitVector z).re := by
  rw [freshQuad,p.unit_wave,h.fresh_symm];rfl

theorem stalk_noise {z : ℕ → Ω} (hz : z ∈ h.safe (k₀)) :
    p.responseAt h (noiseMove w) 0 z =
      p.freshQuad h φ 0 z - (p.insertionAt h (noiseMove w) 0 z).re := by
  obtain ⟨hm,hk⟩ := clamp_dry h (h.safe_good hz).1
  rw [p.noise_response h _ z hz,sandwiched,quadratic,hm,hk,
    ContinuousLinearMap.neg_apply,inner_neg_left,Complex.neg_re,neg_neg]
  rfl

theorem stalk_mass (ht : (c₀).S = σ^2) (z : ℕ → Ω) :
    p.responseAt h (scalarMove σ) 0 z =
      -(massFull (c₀) z).re - (p.insertionAt h (scalarMove σ) 0 z).re := by
  rw [p.scalar_response,waveSquare,p.unit_wave,massFull,← Complex.ofReal_inv,
    Complex.re_ofReal_mul,ht,one_div,neg_mul]

def mixture (σ a b : ℝ) (z : ℕ → Ω) :=
  p.velocityMode h lengthMove z + a*p.velocityMode h (scalarMove σ) z +
    b/(2*h.data.g^2)*p.velocityMode h (noiseMove w) z

theorem stalk_sum (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hg : 0 < w.2.1.2.1)
    (σ a b : ℝ) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe (k₀)), obs 0 (p.forwardMap h σ z (1,a,b,0)) =
      p.responseAt h lengthMove 0 z + a*p.responseAt h (scalarMove σ) 0 z +
        b/(2*h.data.g^2)*p.responseAt h (noiseMove w) 0 z := by
  let r := b/(2*w.2.1.2.1^2)
  have he : ((1,a,b,0) : Velocity MatrixData) = (1,0,0,0) +
      a • ((0,1,0,0) : Velocity MatrixData) + r • ((0,0,2*w.2.1.2.1^2,0) : Velocity MatrixData) := by
    ext <;> simp [Prod.smul_mk]
    exact (div_mul_cancel₀ _ (by positivity)).symm
  have hc : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  filter_upwards [p.response_ae h hw lengthMove 0,p.response_ae h hw (scalarMove σ) 0,
    p.response_ae h hw (noiseMove w) 0] with z h₁ h₂ h₃
  rw [p.factorAt_zero,one_mul] at h₁ h₂ h₃
  simp only [forwardMap,LinearMap.comp_apply,he,map_add,map_smul,
    length_forward,scalar_forward,noise_forward _ hg,h₁,h₂,h₃,hc,smul_eq_mul,r]

theorem stalk (d : JetSplit φ) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hg : 0 < w.2.1.2.1) (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (ht : (c₀).S = σ^2) (a b : ℝ) :
    let F := full φ (Seed.copy W 0) h.data.i (c₀) d h.data.g a b
    (fun z => F z - (p.tangentMode h σ a b z:ℂ)) =ᵐ[ν₀]
      fun z => ((h.safe (k₀))ᶜ.indicator F z) - (-(p.mixture h σ a b z:ℂ)) := by
  intro F
  filter_upwards [(ae_restrict_iff' (h.safe_meas p.bound)).mp (p.stalk_sum h hw hg σ a b),
    h.derivative_eq d hi] with z hz hd
  by_cases hh : z ∈ h.safe (k₀)
  · rw [indicator_of_not_mem (show z ∉ (h.safe (k₀))ᶜ from fun h' => h' hh),
      zero_sub,neg_neg,tangentMode,indicator_of_mem hh,hz hh,p.stalk_noise h hh,
      p.stalk_mass h ht,p.length_response h d z hd]
    simp only [mixture,velocityMode,indicator_of_mem hh]
    have hm : (F z).re = d.a*p.freshQuad h d.up 0 z - d.b*p.freshQuad h d.down 0 z -
        a*(massFull (c₀) z).re + b/(2*h.data.g^2)*p.freshQuad h φ 0 z := by
      simp only [F,full,dispatch,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul,stalk_core]
      ring
    have hr : ((F z).re:ℂ) = F z := full_real φ (Seed.copy W 0) h.data.i (c₀) d h.data.g a b z
    rw [← hr,
      ← Complex.ofReal_sub]
    congr 1
    rw [hm];ring
  · simp [tangentMode,hh,mixture,velocityMode]
end Shot
end Gauge
end Critical.Shield.Method.Vary
