import Critical.TangentFlowJumpBall
import Critical.TangentFlowJumpResponse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpPlaneInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpPlaneTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Outer.Block Outer.Start Metric Tangent.Even
local notation "ν₁" => Seed.product P

namespace Room

private theorem price_column {G : KineticMatrix} (hG : matrixCube G (1/8))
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

theorem push_patch (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (ht : (h.contact hj hy).S = σ^2) (hu : σ^2 ≤ 1)
    (hs : 0 < σ) {k : I} (hE : MeasurableSet E) (he : E ⊆ h.safe j)
    {V : (ℕ → Ω) → Op}
    (hV : ∀ᵐ z ∂(ν₀).restrict E,
      V z = h.tangentJet j z v ∨ V z = (h.tangentJet j z v).adjoint)
    (hb : ∀ x, Capped ((ν₀).restrict E) 8 (fun z =>
      ballNorm x (2*σ) (Shot.sandwich (h.contact hj hy) z v.2.1 (h.jet v s.surface j z) (e k))) L) :
    PatchBound (ν₁) E σ (jumpWeight (σ^2) 3 k * L)
      (fun z => Cubic.pushed (Readout.reference h.data) (h.fixedField j) y v.2.1 (V z) z k) := by
  let a := h.contact hj hy
  let c := ((a.base^2/Shot.shortAt a k:ℝ):ℂ)
  refine PatchBound.scaled (c:=c) hE hs hb ?_ ?_
  · have hr : (ν₀).restrict E ≤ (ν₀).restrict (h.safe j) :=
      Measure.restrict_mono he le_rfl
    filter_upwards [hV,ae_mono hr (h.tangent_symm hw hj v),
        ae_mono hr (h.tangentJet_eq hw hj v)] with z hz hp hv
    have hh : V z = h.jet v s.surface j z := by
      refine Eq.trans ?_ hv
      rcases hz with hz|hz
      · exact hz
      rw [hz]
      refine ContinuousLinearMap.ext fun f => ?_
      apply ext_inner_right ℂ
      intro g
      rw [ContinuousLinearMap.adjoint_inner_left,hp]
    rw [hh]
    have hu := Shot.pushed_plane a z k v.2.1 (h.jet v s.surface j z)
    change Cubic.pushed _ _ (- -y) _ _ _ _ = _ at hu
    rwa [neg_neg] at hu
  · have hs' := Shot.short_pos a k
    have hp := a.base_pos
    have hh : a.S ≤ 1 := ht.trans_le hu
    have he : a.S / Shot.shortAt a k ≤ jumpWeight (σ^2) 3 k := by
      refine (price_column h.cube a.positive hh k).trans_eq ?_
      rw [show a.S = _ from ht]
      rfl
    have hb' : a.base ≤ a.S := cutoffGreenSymbol_le_time zero_lt_one
    rw [show ‖c‖ = a.base^2 / Shot.shortAt a k by
      unfold c;rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hb' 2) hs'.le).trans ?_
    exact le_trans (le_of_eq (by rw [← ht]; ring))
      (mul_le_mul_of_nonneg_right he (sq_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary
