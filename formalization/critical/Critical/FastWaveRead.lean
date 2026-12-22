import Critical.FastColumnCumulants
import Critical.StayGreen

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastWaveReadSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastWaveReadOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open Modes Trajectory.Body

def Frame (d : Modes.Sample Ω) (x : Coordinates.Kinetic) : Prop :=
  ∀ k, d.ref.D (Stay.wave k) = (refSymbol x k:ℂ) • torusOperatorMode 1 k

theorem frame_matrix {x : Coordinates.Kinetic} (h : matrixCube (Trajectory.Body.G (0,0,x)) (1/8))
    (hf : d.ref.D = (matrixKinetic (Trajectory.Body.G (0,0,x)) h).D) : Frame d x := by
  intro k
  rw [hf,matrixKinetic_eq_heat]
  exact Stay.D_wave _ _ _

theorem symbol_sub (a x : Coordinates.Kinetic) (k : I) :
    refSymbol x k - refSymbol a k = metricSymbol (x-a) k := by
  have he := symbol_add a (x-a) 1 k
  rw [one_smul,add_sub_cancel,one_mul] at he
  rw [he,add_sub_cancel_left]

def source (d : Modes.Sample Ω) (x a : Coordinates.Kinetic) (k : I) (z : Ω) : E₀ :=
  d.V z (torusOperatorMode 1 k) + (metricSymbol (x-a) k:ℂ) • torusOperatorMode 1 k

def scattering (d : Modes.Sample Ω) (t : ℝ) (x a : Coordinates.Kinetic)
    (k : I) (z : Ω) : ℝ :=
  quadratic (reaction d t a z) (source d x a k z) (source d x a k z)

def residual (d : Modes.Sample Ω) (t : ℝ) (x a : Coordinates.Kinetic)
    (k : I) (z : Ω) : ℝ :=
  scattering d t x a k z - entry (torusOperatorMode 1 k) (d.V z)

theorem solve_entry {e v : E₀} {R : Op} {p : ℝ} (he : ‖e‖ = 1) (hr : Symmetric R)
    (h : (p:ℂ) • R e + R v = e) :
    diagonal e p R = quadratic R v v - (⟪e,v⟫_ℂ).re := by
  have h₀ := congrArg (fun u => (⟪e,u⟫_ℂ).re) h
  have h₁ := congrArg (fun u => (⟪v,u⟫_ℂ).re) h
  have h₂ : (⟪v,e⟫_ℂ).re = (⟪e,v⟫_ℂ).re := by
    simpa only [inner_conj_symm] using Complex.conj_re (⟪e,v⟫_ℂ)
  have h₃ : (⟪v,R e⟫_ℂ).re = (⟪e,R v⟫_ℂ).re := by
    rw [← hr]
    simpa only [inner_conj_symm] using Complex.conj_re (⟪e,R v⟫_ℂ)
  simp only [inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K,he,one_pow,RCLike.ofReal_one,Complex.one_re,h₂,h₃] at h₀ h₁
  unfold diagonal entry quadratic
  linear_combination p*h₀ - h₁

namespace Secure
variable (h : Secure d t a M) (g : Frame d x)
include h g

theorem solve_wave (k : I) (z : Ω) :
    (refSum t a k:ℂ) • reaction d t a z (torusOperatorMode 1 k) +
      reaction d t a z (source d x a k z) = torusOperatorMode 1 k := by
  have hh := (h.solve z).1.inverse_apply (Stay.wave k)
  change reaction d t a z (d.A z (Stay.wave k) + screen t a (torusOperatorMode 1 k)) = _ at hh
  rw [Sample.apply,g,Stay.wave_coe,screen,harmonics_mode (shift_sum h.positive h.small)] at hh
  rw [source,← symbol_sub,refSum,← map_smul,← map_add]
  refine Eq.trans (congrArg (reaction d t a z) ?_) hh
  rw [Complex.ofReal_add,Complex.ofReal_sub,add_smul,sub_smul]
  abel

theorem read_wave (k : I) (z : Ω) :
    ordinary d t a k z = residual d t x a k z - metricSymbol (x-a) k := by
  have hn := (torusOperatorMode_orthonormal 1).norm_eq_one k
  rw [ordinary,solve_entry hn (h.symmetric z) (h.solve_wave g k z),residual,scattering]
  simp only [source,entry,inner_add_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,hn,one_pow,RCLike.ofReal_one,mul_one,Complex.add_re,
      Complex.ofReal_re]
  ring

theorem read_constant (z : Ω) :
    ordinary d t a 0 z = quadratic (reaction d t a z) (d.V z (torusOperatorMode 1 0))
      (d.V z (torusOperatorMode 1 0)) - entry (torusOperatorMode 1 0) (d.V z) := by
  simp only [h.read_wave g,residual,scattering,source,symbol_zero,Complex.ofReal_zero,
    zero_smul,add_zero,sub_zero]

end Secure
end Critical.LinearFlow.Meter

