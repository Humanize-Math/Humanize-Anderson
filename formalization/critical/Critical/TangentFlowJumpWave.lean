import Critical.TangentFlowJumpTail
import Critical.TangentFlowJumpSlice
import Critical.TangentFlowJumpRead
import Critical.TangentStartTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpWaveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpWaveTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open Outer.Block Outer.Start
local notation "ν₁" => Seed.product P

namespace Room

private theorem column_bound {G : KineticMatrix} (hG : matrixCube G (1/8))
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (k : I) :
    t / cutoffGreenSymbol t (matrixSymbol G k) ≤ 3*(1+t*frequency k) := by
  have hp : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  have h₁ := cutoffGreenSymbol_pos ht hp
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hre : 1 / cutoffGreenSymbol t (matrixSymbol G k) =
      matrixSymbol G k + correctionSymbol t (matrixSymbol G k) := by
    rw [div_eq_iff h₁.ne',mul_comm,cutoffGreenSymbol_mul_regularized ht hp]
  have hs : matrixSymbol G k ≤ 3/2*(1+frequency k) := hG.upper k
  rw [div_eq_mul_inv,← one_div (cutoffGreenSymbol t (matrixSymbol G k)),hre]
  refine (mul_le_mul_of_nonneg_left (add_le_add hs (correctionSymbol_le_inv_time ht hp))
    ht.le).trans ?_
  rw [mul_add,mul_inv_cancel₀ ht.ne']
  nlinarith only [hu,mul_nonneg ht.le hf]

variable (h : s.Room w)
local notation "a₀" => Readout.reference h.data

theorem wave_column (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : ℕ → Ω) (k : I) :
    Cubic.wave (a₀) (h.fixedField j) y z (e k) =
      (Shot.waveAt (h.contact hj hy) z k : H) := by
  let a := h.contact hj hy
  rw [Shot.flow_wave]
  conv_lhs => rw [show y = -a.s by exact (neg_neg y).symm]
  change Cubic.liftWave a.a (-a.s) (arcPotential a.a a.b (-a.s) z) (e k) = _
  rw [a.arc_field]

theorem wave_patch (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j)
      {σ : ℝ}, 0 < σ → 2*Real.pi*σ ≤ 1 → (h.contact hj hy).S = σ^2 →
      ∀ (k : I) (E : Set (ℕ → Ω)), PatchBound (ν₁) E σ (C*(1+σ^2*frequency k))
        (fun z => Cubic.wave (Readout.reference h.data) (h.fixedField j) y z (e k)) := by
  obtain ⟨C,hC,hc⟩ := green_profile (Ω := ℕ → Ω) q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost) 0
  refine ⟨C*3,by positivity,?_⟩
  intro A w s h j hj y hy σ hs hπ ht k E
  let a := h.contact hj hy
  let b := C*3*(1+σ^2*frequency k)
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hb : 0 ≤ b := by unfold b; positivity
  have hu : σ ≤ 1 :=
    (show σ ≤ 2*Real.pi*σ from le_mul_of_one_le_left hs.le
      (by linarith only [Real.two_le_pi])).trans hπ
  have hh : a.S ≤ 1 := ht.trans_le (pow_le_one₀ hs.le hu)
  have he : a.S / Shot.shortAt a k ≤ 3*(1+σ^2*frequency k) := by
    refine (column_bound h.cube a.positive hh k).trans_eq ?_
    rw [show a.S = _ from ht]
  refine ⟨hb,fun _ => ⟨fun _ => b,fun _ => hb,Major.fixed (by decide) hb,?_⟩⟩
  intro z v hv
  have hr := hc hs hπ h.cube a rfl ht z (h.prior_prepared hj hy hs ht z)
  have hx := hr.plain k hv
  rw [Shot.green_plane,inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Shot.short_pos a k)] at hx
  dsimp only
  rw [h.wave_column hj hy]
  refine le_of_mul_le_mul_left (hx.trans ?_) (Shot.short_pos a k)
  have hh' : C*σ^2 ≤ Shot.shortAt a k*b := by
    rw [← ht]
    exact (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (Shot.short_pos a k)).mp he) hC).trans_eq (by unfold b;ring)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hh' (sq_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
end Room
end Gauge
end Critical.Shield.Method.Vary
