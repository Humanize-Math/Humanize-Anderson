import Critical.OriginBeamControl
import PaperAlignment.InitialBeam

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iniPilotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance iniPilotTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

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



variable {X Y U : Ω → ℝ}
local notation "μ" => (P : Measure Ω)

theorem Pilot.noise_at {δ : ℝ} (h : Pilot P X Y g)
    (hδ : 0 < δ) (herr : SquareBound μ (fun z => X z-Y z) (2*δ*g))
    (hu : modeCost P (fun z => U z-Y z) (8*δ*g)) :
    |2 * (∫ z, X z*U z ∂μ)-2*g^2| ≤ 36*δ*g^2 := by
  have hy : SquareBound μ Y g := by
    refine ⟨h.positive.le,?_,?_⟩ <;> simp only [Real.norm_eq_abs,sq_abs]
    exacts [h.second,h.value.le]
  obtain ⟨h₁,h₂⟩ := h.cross hu
  obtain ⟨h₃,h₄⟩ := herr.multiply hy (h.int.sub h.leading) h.leading
  have he : (fun z => X z*U z) = fun z =>
      X z*(U z-Y z)+((X z-Y z)*Y z+Y z^2) := by
    ext z;ring
  rw [he,integral_add h₁ (by exact h₃.add h.second),integral_add h₃ h.second,h.value]
  apply abs_le.mpr
  rw [abs_le] at h₂ h₄
  constructor <;> linarith only [h₂,h₄,mul_nonneg hδ.le (sq_nonneg g)]

open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y


theorem mass_noise_at {δ : ℝ} (hδ : 0 < δ) (hu' : δ ≤ 1) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (ht : (c₀).S = σ^2) (hp : Pilot (Seed.product P) (p.centeredMode h) (baseMode h) w.2.1.2.1)
    (herr : SquareBound ν₀ (fun z => p.centeredMode h z - baseMode h z) (2*δ*w.2.1.2.1))
    (hm : modeCost (Seed.product P) ((h.safe (k₀)).indicator (p.massMode h)) (5*w.2.1.2.1))
    (hn : modeCost (Seed.product P) ((h.safe (k₀)).indicator (p.noiseMode h)) (5*δ*w.2.1.2.1))
    (h₁ : modeCost (Seed.product P) (p.velocityMode h (scalarMove σ)) (δ*w.2.1.2.1))
    (h₂ : modeCost (Seed.product P) (p.velocityMode h (noiseMove w)) (δ*w.2.1.2.1))
    (hx : modeCost (Seed.product P) ((h.safe (k₀))ᶜ.indicator (baseMode h)) (2*δ*w.2.1.2.1)) :
    let T := p.varianceRow h hw σ
    |T (0,1,0,0)| ≤ 24*w.2.1.2.1^2 ∧ |T (0,0,w.2.1.2.1,0)-w.2.1.2.1| ≤ 18*δ*w.2.1.2.1 := by
  intro T
  have hg := hp.positive
  have h₃ : p.responseMode h (scalarMove σ) = fun z =>
      (h.safe (k₀)).indicator (p.massMode h) z - p.velocityMode h (scalarMove σ) z := by
    ext z
    unfold responseMode massMode velocityMode
    by_cases hz : z ∈ h.safe (k₀)
    · rw [indicator_of_mem hz,indicator_of_mem hz,indicator_of_mem hz,ht,p.scalar_response]
    · simp [hz]
  have h₄ : (fun z => p.responseMode h (noiseMove w) z - baseMode h z) = fun z =>
      (h.safe (k₀)).indicator (p.noiseMode h) z - p.velocityMode h (noiseMove w) z -
        (h.safe (k₀))ᶜ.indicator (baseMode h) z := by
    ext z
    unfold responseMode velocityMode
    by_cases hz : z ∈ h.safe (k₀)
    · rw [indicator_of_mem hz,indicator_of_mem hz,indicator_of_mem hz,
        indicator_of_not_mem (show z ∉ (h.safe (k₀))ᶜ by simpa using hz),p.noise_on h hz]
      ring
    simp [hz]
  constructor
  · have hh : modeCost (Seed.product P) (p.responseMode h (scalarMove σ)) (6*w.2.1.2.1) :=
      h₃.symm ▸ (hm.sub h₁).relax (by linarith only [mul_le_mul_of_nonneg_right hu' hg.le])
    unfold T
    rw [variance_mode,scalar_forward]
    exact (hp.cross hh).2.trans_eq (by ring)
  have hh : modeCost (Seed.product P)
      (fun z => p.responseMode h (noiseMove w) z - baseMode h z) (8*δ*w.2.1.2.1) := by
    rw [h₄]
    exact ((hn.sub h₂).sub hx).relax (by linarith only [hg])
  have he : T (0,0,2*w.2.1.2.1^2,0) = (2*w.2.1.2.1)*T (0,0,w.2.1.2.1,0) := by
    rw [show ((0,0,2*w.2.1.2.1^2,0) : Velocity MatrixData) = (2*w.2.1.2.1) • ((0,0,w.2.1.2.1,0) : Velocity MatrixData) by
      ext <;> simp [Prod.smul_mk]; ring,map_smul,smul_eq_mul]
  have h₅ : |T (0,0,2*w.2.1.2.1^2,0)-2*w.2.1.2.1^2| ≤ 36*δ*w.2.1.2.1^2 := by
    unfold T
    rw [variance_mode,noise_forward σ hg]
    exact hp.noise_at hδ herr hh
  rw [he,show (2*w.2.1.2.1)*T (0,0,w.2.1.2.1,0)-2*w.2.1.2.1^2 = 2*w.2.1.2.1*(T (0,0,w.2.1.2.1,0)-w.2.1.2.1) by ring,abs_mul,
    abs_of_pos (by positivity : 0 < 2*w.2.1.2.1)] at h₅
  exact le_of_mul_le_mul_left (h₅.trans_eq (by ring)) (by positivity : 0 < 2*w.2.1.2.1)

end Shot
end Gauge
end Critical.Shield.Method.Vary
