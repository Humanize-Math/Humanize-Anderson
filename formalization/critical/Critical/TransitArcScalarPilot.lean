import Critical.TransitArcScalarBeam
import Critical.OriginSlopeColumn
import Critical.OriginBeamControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarPilotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcScalarPilotTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



variable {X Y U : Ω → ℝ}
local notation "μ" => (P : Measure Ω)

theorem Pilot.noise_rate (h : Pilot P X Y g)
    (hX : SquareBound μ (fun z => X z-Y z) R)
    (hu : modeCost P (fun z => U z-Y z) (3*R)) :
    |2 * (∫ z, X z*U z ∂μ)-2*g^2| ≤ 14*g*R := by
  have hy : SquareBound μ Y g := by
    refine ⟨h.positive.le,?_,?_⟩ <;> simp only [Real.norm_eq_abs,sq_abs]
    exacts [h.second,h.value.le]
  obtain ⟨h₁,h₂⟩ := h.cross hu
  obtain ⟨h₃,h₄⟩ := hX.multiply hy (h.int.sub h.leading) h.leading
  have he : (fun z => X z*U z) = fun z =>
      X z*(U z-Y z)+((X z-Y z)*Y z+Y z^2) := by
    ext z;ring
  rw [he,integral_add h₁ (by exact h₃.add h.second),integral_add h₃ h.second,h.value]
  apply abs_le.mpr
  rw [abs_le] at h₂ h₄
  constructor <;> linarith only [h₂,h₄,mul_nonneg h.positive.le hX.pos]

open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

theorem noise_accuracy (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (σ : ℝ) (hp : Pilot (Seed.product P) (p.centeredMode h) (baseMode h) w.2.1.2.1)
    (hX : SquareBound ν₀ (fun z => p.centeredMode h z - baseMode h z) R)
    (hn : modeCost (Seed.product P) ((h.safe (k₀)).indicator (p.noiseMode h)) R)
    (h₂ : modeCost (Seed.product P) (p.velocityMode h (noiseMove w)) R)
    (hx : modeCost (Seed.product P) ((h.safe (k₀))ᶜ.indicator (baseMode h)) R) :
    let T := p.varianceRow h hw σ
    |T (0,0,w.2.1.2.1,0)-w.2.1.2.1| ≤ 7*R := by
  intro T
  have hg := hp.positive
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
  have hh : modeCost (Seed.product P)
      (fun z => p.responseMode h (noiseMove w) z - baseMode h z) (3*R) := by
    rw [h₄]
    exact ((hn.sub h₂).sub hx).relax (by linarith only [hg])
  have he : T (0,0,2*w.2.1.2.1^2,0) = (2*w.2.1.2.1)*T (0,0,w.2.1.2.1,0) := by
    rw [show ((0,0,2*w.2.1.2.1^2,0) : Velocity MatrixData) = (2*w.2.1.2.1) • ((0,0,w.2.1.2.1,0) : Velocity MatrixData) by
      ext <;> simp [Prod.smul_mk]; ring,map_smul,smul_eq_mul]
  have h₅ : |T (0,0,2*w.2.1.2.1^2,0)-2*w.2.1.2.1^2| ≤ 14*w.2.1.2.1*R := by
    unfold T
    rw [variance_mode,noise_forward σ hg]
    exact hp.noise_rate hX hh
  rw [he,show (2*w.2.1.2.1)*T (0,0,w.2.1.2.1,0)-2*w.2.1.2.1^2 = 2*w.2.1.2.1*(T (0,0,w.2.1.2.1,0)-w.2.1.2.1) by ring,abs_mul,
    abs_of_pos (by positivity : 0 < 2*w.2.1.2.1)] at h₅
  exact le_of_mul_le_mul_left (h₅.trans_eq (by ring)) (by positivity : 0 < 2*w.2.1.2.1)

theorem matrix_accuracy (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ)
    (hp : Pilot (Seed.product P) (p.centeredMode h) (baseMode h) w.2.1.2.1)
    (hx : ∀ i j, modeCost (Seed.product P) (p.cellMode h i j) R)
    (hv : ∀ u : MatrixData, ‖u‖ ≤ 1 →
      modeCost (Seed.product P) (p.velocityMode h (kineticMove u)) R) :
    let T := p.varianceRow h hw σ
    ∀ u : MatrixData, |T (0,0,0,u)| ≤ 68*w.2.1.2.1*R * ‖u‖ := by
  intro T
  have hh (u : MatrixData) (hu : ‖u‖ ≤ 1) : |T (0,0,0,u)| ≤ 68*w.2.1.2.1*R := by
    have hc := (modeCost.linear hx (kineticMove u).2.1 hu).sub (hv u hu)
    unfold T
    rw [variance_mode,matrix_forward,matrix_mode]
    exact (hp.cross hc).2.trans_eq (by ring)
  intro u
  by_cases hn : u = 0
  · subst u
    change |T 0| ≤ _
    simp
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ ≤ 1 := by simp [v,norm_smul,hn]
  have hu : (0,0,0,u) = ‖u‖ • ((0,0,0,v) : Velocity MatrixData) := by
    simp [Prod.smul_mk,v,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  rw [hu,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (norm_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hh v hv) (norm_nonneg _)

end Shot
open Outer Shot

theorem ReadCost.pilot_rate {hu : β ≤ 1/100000000} (he : ReadCost W φ m B J N hu)
    (hp : w ∈ Plate β J A) (hv : BaseWindow φ β J N)
    (ht : Tangent.Origin.Window φ J C N)
    (p : Fit N A θ) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64)
    (ha : hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-β*A))) :
    let r := s.scheduled p hu (Nat.zero_le _)
    let h := hw.self_of_nhds
    SquareBound ν₀ (fun z => r.centeredMode h z -
      primary φ (Seed.copy W 0) h.data.i w.2.1.2.1 z) (w.2.1.2.1/1000/root N^5) := by
  intro r h
  obtain ⟨hs,hb⟩ := Plate.origin hp ht hu p hg hq
  obtain ⟨hp',-, -,hQ,-⟩ := hv hp hu p hs
  have hi : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have hi' := r.mode_integrable h
  have hb' : |(Real.exp (-(-w.1))*stretch N A θ (-w.1))^2*(w.2.1.1-1)| ≤
      root N ^ 5 * w.2.1.2.1 ^ 2 := hb.mass
  exact primary_fifth (Seed.copy W 0) h.data.i hQ hi hp' hs hb'
    hi' (he s hw p hp ha hQ 0 0)

end Gauge
end Critical.Shield.Method.Vary
