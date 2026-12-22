import Critical.FastWaveDeriv

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastWaveInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

/-- Clipping is carried by the unperturbed sample with its own constant mode. -/
theorem first_diagonal (hx : Inside N x) (z : ℕ → Ω) :
    Meter.entry unitVector ((s.gridPhase 0 x).V z) = x.1-1 - s.clamp x z := by
  let i := (record s.pos x).i
  let V := Seed.copy W 0
  let f := clampedPotential B i.strength i.ε (φ.sample V i.ε z)
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  have he : (s.gridPhase 0 x).V z = -initialEffectivePotential B i.strength i.ε
      ((record s.pos x).c-1) (Resampling.field φ V i (restore W z)) := rfl
  have hi : Integrable (fun y => (f y).re) :=
    (Complex.continuous_re.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he' : Resampling.field φ V i (restore W z) = φ.sample V i.ε z := restore_field W φ _ _
  rw [Meter.entry,he,he',(values s.pos _ hx).1,ContinuousLinearMap.neg_apply,inner_neg_right,
    Complex.neg_re,initialEffectivePotential,constant_integral,s.clamp_integral]
  simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply,Complex.sub_re,
    Complex.ofReal_re]
  change -(∫ y, (f y).re-(x.1-1)) = x.1-1-(∫ y, (f y).re)
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,
    neg_sub]

def firstSquare (a : Coordinates.Kinetic) (x : State) (z : ℕ → Ω) :=
  let d := s.gridPhase 0 x
  Meter.quadratic (Meter.reaction d (s.grid.t 0) a z)
    (d.V z unitVector) (d.V z unitVector)

def firstMark (a L : Coordinates.Kinetic) (b : ℝ → State) (σ r : ℝ) (z : ℕ → Ω) :=
  σ⁻¹ * deriv (fun u => s.firstSquare a (b u) z) r -
    Meter.jetEnergy (s.gridPhase 0 (b r)) (s.grid.t 0) a L z

theorem first_expansion (hx : Inside N x) (hf : Meter.Frame (s.gridPhase 0 x) (kinetic x))
    (h : Meter.Secure (s.gridPhase 0 x) (s.grid.t 0) a Hs) (z : ℕ → Ω) :
    Meter.ordinary (s.gridPhase 0 x) (s.grid.t 0) a 0 z =
      s.firstSquare a x z + s.clamp x z - (x.1-1) := by
  rw [h.read_constant hf]
  change s.firstSquare a x z - Meter.entry unitVector ((s.gridPhase 0 x).V z) = _
  rw [s.first_diagonal hx]
  ring

theorem mark_expansion (z : ℕ → Ω)
    (he : ∀ᶠ u in 𝓝 r, Inside N (b u) ∧ Meter.Frame (s.gridPhase 0 (b u)) (kinetic (b u)) ∧
      Meter.Secure (s.gridPhase 0 (b u)) (s.grid.t 0) a Hs)
    (hc : DifferentiableAt ℝ (fun u => (b u).1) r)
    (hd : HasDerivAt (fun u => s.clamp (b u) z) (s.clampMark b r z) r)
    (hr : HasDerivAt (fun u => Meter.reaction (s.gridPhase 0 (b u))
      (s.grid.t 0) a z) (pulse₀ z) r) (L : Coordinates.Kinetic) (σ : ℝ) :
    Meter.observed (s.gridPhase 0 (b r)) (s.grid.t 0) a L pulse₀ σ z =
      s.firstMark a L b σ r z + σ⁻¹*s.clampMark b r z -
        σ⁻¹ * deriv (fun u => (b u).1) r := by
  let d := s.gridPhase 0 (b r)
  have ho : HasDerivAt (fun u => Meter.ordinary (s.gridPhase 0 (b u)) (s.grid.t 0) a 0 z)
      (Meter.tangentEntry d (s.grid.t 0) a pulse₀ a 0 z) r := by
    rw [Meter.tangentEntry,Meter.moved_self]
    exact ((Meter.entry_deriv unitVector hr).const_mul ((Meter.refSum (s.grid.t 0) a 0)^2)).sub_const _
  have hh : HasDerivAt (fun u => s.firstSquare a (b u) z)
      (Meter.tangentEntry d (s.grid.t 0) a pulse₀ a 0 z - s.clampMark b r z +
        deriv (fun u => (b u).1) r) r := by
    refine ((ho.sub hd).add (hc.hasDerivAt.sub_const 1)).congr_of_eventuallyEq ?_
    filter_upwards [he] with u hu
    rw [s.first_expansion hu.1 hu.2.1 hu.2.2 z]
    ring
  rw [he.self_of_nhds.2.2.observed_eq,firstMark,hh.deriv]
  unfold d
  ring

end Gauge
end Critical.Shield.Method.Vary

