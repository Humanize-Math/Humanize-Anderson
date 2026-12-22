import Critical.MeterMotion
import Critical.MeterJet

/-! A compensated operator tangent substitutes directly into the
samplewise inverse variation. Only its expectation on the good event
and a quadratic truncation budget are needed for the local test. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Shot
variable (p : s.Shot y) {v : Input} {E : Set (ℕ → Ω)}
    {D : (ℕ → Ω) → UnitTorusOperator} {H Γ I : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
    {U : (ℕ → Ω) → H →L[ℝ] UnitTorusOperator}

def gradient (w : Input) (U : (ℕ → Ω) → H →L[ℝ] UnitTorusOperator)
    (z : ℕ → Ω) : H →L[ℝ] ℝ :=
  let f : UnitTorusL2 := p.state w z
  (-(refValue y^2)⁻¹) • ((Complex.reCLM.comp (((innerSL ℂ f).comp
    (ContinuousLinearMap.apply ℂ UnitTorusL2 f)).restrictScalars ℝ)).comp (U z))

omit [CompleteSpace H] in
theorem combine (w v : Input) (D : (ℕ → Ω) → UnitTorusOperator)
    (U : (ℕ → Ω) → H →L[ℝ] UnitTorusOperator) (Z : (ℕ → Ω) → H) (z : ℕ → Ω) :
    p.differential w v D z + p.gradient w U z (Z z) =
      p.differential w v (fun z => D z + U z (Z z)) z := by
  let f : UnitTorusL2 := p.state w z
  have he : (⟪f,U z (Z z) f⟫_ℂ).re = (⟪U z (Z z) f,f⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  have hg : p.gradient w U z (Z z) =
      -(refValue y^2)⁻¹ * (⟪f,U z (Z z) f⟫_ℂ).re := rfl
  rw [hg,he,differential,differential,ContinuousLinearMap.add_apply,← add_assoc,inner_add_left,
    inner_add_left,Complex.add_re,Complex.add_re]
  unfold f
  simp only [inner_add_left,Complex.add_re]
  ring

def Balanced (w v : Input) (V : ℝ) : Prop :=
  ∃ (E : Set (ℕ → Ω)) (D : (ℕ → Ω) → UnitTorusOperator) (Z : (ℕ → Ω) → ℝ)
    (M T : ℝ), MeasurableSet E ∧ s.Differential (s.grid.firstFace y) w v E D ∧
    Integrable Z ν₀ ∧ (∫ z, Z z ∂ν₀) = 0 ∧ Integrable (fun z => Z z^2) ν₀ ∧
    IntegrableOn (fun z => |p.differential w v D z + Z z|) E ν₀ ∧
    SquareSecants ν₀ p.sample w v M ∧ 0 < T ∧
    (∫ z in E, |p.differential w v D z + Z z| ∂ν₀) +
      ((ν₀).real Eᶜ*T + (2*M + 2*(∫ z, Z z^2 ∂ν₀))/T) ≤ V

theorem balanced_motion (b : Motion (ℕ → Ω) Γ I H)
    (hm : MeasurableSet E) (hd : s.Differential (s.grid.firstFace y) w v E D)
    (hu : b.Usable ν₀ ρ (p.sample w) (p.gradient w U))
    (hi : Integrable (fun z => (p.gradient w U z (b.average ρ z))^2) ν₀)
    (hf : IntegrableOn (fun z =>
      |p.differential w v (fun z => D z + U z (b.average ρ z)) z|) E ν₀)
    {T V : ℝ} (hs : SquareSecants ν₀ p.sample w v M) (ht : 0 < T)
    (hp : (∫ z in E, |p.differential w v (fun z => D z + U z (b.average ρ z)) z| ∂ν₀) +
      ((ν₀).real Eᶜ*T + (2*M + 2*(∫ z, (p.gradient w U z (b.average ρ z))^2 ∂ν₀))/T) ≤ V) :
    p.Balanced w v V := by
  obtain ⟨hl,he⟩ := b.admissible hu
  refine ⟨E,D,fun z => p.gradient w U z (b.average ρ z),M,T,hm,hd,hl,he,hi,?_,hs,ht,?_⟩
  · simp_rw [p.combine w v D U (b.average ρ)]
    exact hf
  · simp_rw [p.combine w v D U (b.average ρ)]
    exact hp

theorem local_ray {V : ℝ} (hw : ∀ᶠ u in 𝓝 w, s.Room u) (h : p.Balanced w v V) :
    Trajectory.LocalRay (s.view y) w v V := by
  obtain ⟨E,D,Z,M,T,hm,hd,hi,hz,hq,hf,hs,ht,hp⟩ := h
  let b : Shift ν₀ p.sample w v := ⟨E,hm,p.differential w v D,p.regular hw hd,Z,hi,hz,hq,hf⟩
  exact b.local_ray hs ht hp (hw.mono fun _ h => p.average h)

end Shot
end Gauge
end Critical.Shield.Method.Vary
