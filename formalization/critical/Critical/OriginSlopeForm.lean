import Critical.OriginSlopeRoom

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovBeamSlopeFormInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovBeamSlopeFormTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

namespace Projection
private theorem gradient_entry (x : ℂ) (r s : ℝ) :
    (⟪(Complex.I * (r:ℂ)) * x,(Complex.I * (s:ℂ)) * x⟫_ℂ).re =
      r*s*(⟪x,x⟫_ℂ).re := by
  change (⟪(Complex.I * (r:ℂ)) • x,(Complex.I * (s:ℂ)) • x⟫_ℂ).re = _
  rw [inner_smul_left,inner_smul_right,← mul_assoc,map_mul,Complex.conj_I,
    Complex.conj_ofReal,show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = ((r*s:ℝ):ℂ) by
      rw [Complex.ofReal_mul]
      rw [show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = -Complex.I^2*(r:ℂ)*(s:ℂ) by ring,
        Complex.I_sq,neg_neg,one_mul]]
  exact Complex.re_ofReal_mul _ _

private theorem parseval (u v : UnitTorusL2) :
    HasSum (fun k : PAM4D.Grid 4 => (⟪(torusOperatorFourierBasis 1).repr u k,
      (torusOperatorFourierBasis 1).repr v k⟫_ℂ).re) (⟪u,v⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : PAM4D.Grid 4 => ⟪e u k,e v k⟫_ℂ) ⟪e u,e v⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map u v]
  exact hh.mapL Complex.reCLM


theorem kinetic (b : State) (u : UnitTorusDomain) :
    (⟪kineticJet b u,(u:H)⟫_ℂ).re =
      gradientForm (G b - 1) (fun i => unitDomainDerivative i u) := by
  let v := (u : UnitTorusL2)
  let d := fun i => unitDomainDerivative i u
  let e := (torusOperatorFourierBasis 1).repr
  let g := G b - 1
  have hg : HasSum (fun k : PAM4D.Grid 4 =>
      ∑ i, ∑ j, g i j * (⟪e (d i) k,e (d j) k⟫_ℂ).re) (gradientForm g d) := by
    exact hasSum_sum (fun i _ => hasSum_sum (fun j _ => (parseval (d i) (d j)).mul_left (g i j)))
  apply (parseval (kineticJet b u) v).unique
  apply hg.congr_fun
  intro k
  dsimp only [v,e,d]
  simp only [kineticJet_repr,unitDomainDerivative_repr,gradient_entry]
  let x := (torusOperatorFourierBasis 1).repr (u:UnitTorusL2) k
  change (⟪((matrixSymbol (G b) k - matrixSymbol 1 k:ℝ):ℂ) • x,x⟫_ℂ).re = _
  rw [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    matrixSymbol,matrixSymbol,add_sub_add_left_eq_sub]
  rw [matrixForm,matrixForm,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show g i j = G b i j - (1:KineticMatrix) i j by rfl]
  dsimp only [x]
  ring

theorem vector_deriv (i : Fin 4) (z : ℕ → Ω) :
    let a := (c₀)
    let X := Slope.vector a i _ h.cube
    X z unitVector = (Real.sqrt a.S:ℂ) • unitDomainDerivative i (correctionAt a z 0) := by
  intro a X
  rw [show X = Slope.vector a i _ h.cube by rfl,Slope.vector,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply]
  congr 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have hs := Outer.Modulation.translated_short a h.cube rfl (a.field z unitVector) k
  rw [zero_add] at hs
  rw [Slope.kernel,torusFourierMultiplier_repr,unitDomainDerivative_repr,
    correction_eq,Slope.lift_action]
  change _ = _ * (torusOperatorFourierBasis 1).repr
    (a.a.shortGreen a.s (a.field z unitVector)) k
  rw [hs,Slope.slope,mul_assoc]

theorem entry (i j : Fin 4) (z : ℕ → Ω) :
    let a := (c₀)
    let X := fun l => Slope.vector a l _ h.cube
    Room.account a.S (X i) (X j) z =
      ⟪unitDomainDerivative i (correctionAt a z 0),unitDomainDerivative j (correctionAt a z 0)⟫_ℂ := by
  intro a X
  have hn : (a.S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.positive.ne'
  have hu (k) : X k z unitVector = (Real.sqrt a.S:ℂ) •
      unitDomainDerivative k (correctionAt a z 0) := vector_deriv p h k z
  rw [Room.account,hu,hu,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_assoc (↑(Real.sqrt a.S) : ℂ),← Complex.ofReal_mul,← sq,
    Real.sq_sqrt a.positive.le,inv_mul_cancel_left₀ hn]

theorem principal_zero (b : State) : principalAt b 0 = 0 := by
  simp [principalAt,bowl,periodicFrequency,matrixForm]

theorem response (u : MatrixData) (z : ℕ → Ω) :
    let a := (c₀)
    let X := fun l => Slope.vector a l _ h.cube
    let b := kineticMove u
    p.responseAt h b 0 z = -(∑ i, ∑ j, (G b.2.1 - 1) i j *
      (Room.account a.S (X i) (X j) z).re) - (p.insertionAt h b 0 z).re := by
  intro a X b
  have hr := p.matrix_test h u 0 z
  simp only [principal_zero,sub_zero,matrixError,edgeAt,mul_zero,
    Complex.ofReal_zero,zero_smul,inner_zero_right,zero_sub,Complex.neg_re,matrixQuad,
    kinetic,gradientForm] at hr
  rw [show b = kineticMove u from rfl,hr]
  have hv (i j) : Room.account a.S (X i) (X j) z =
      ⟪unitDomainDerivative i (correctionAt a z 0),unitDomainDerivative j (correctionAt a z 0)⟫_ℂ :=
    entry p h i j z
  simp_rw [hv]
  rfl

end Projection

end Shot
end Gauge
end Critical.Shield.Method.Vary

