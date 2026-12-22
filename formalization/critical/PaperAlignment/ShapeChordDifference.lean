import PaperAlignment.ShapeChordSolution

/-! A two-sample resolvent identity with the anchor on the second leg. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)


private theorem symbol_eq (x v : State) (θ : ℝ) (k : Grid 4) :
    matrixSymbol (G (x+θ • v)) k - matrixSymbol (G x) k =
      θ*(matrixSymbol (G v) k - matrixSymbol 1 k) := by
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem joint_kineticJet_eq {v : Input} {θ : ℝ} (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room (w+θ • v))
    (j : ℕ) (f : UnitTorusDomain) :
    (g.stage j).ref.D f - (h.stage j).ref.D f = (θ:ℂ) • kineticJet v.2.1 f := by
  rw [g.kinetic_stage,h.kinetic_stage]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_sub,map_smul,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 2
  rw [Gauge.Room.data,Gauge.Room.data,(values _ _ g.inside).2.2,(values _ _ h.inside).2.2]
  exact symbol_eq w.2.1 v.2.1 θ k

theorem sample_difference {v : Input} {θ : ℝ} (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room (w+θ • v))
    (ht : θ ≠ 0) (z : ℕ → Ω) :
    ((reroute p r₁).sample (w+θ • v) z - p.sample w z)/θ =
      -(⟪kineticJet v.2.1 (p.state w z) +
          (θ⁻¹ • ((F.pinned r₁).potentialAt (F.grid.firstFace y) (w+θ • v) z -
            (F.pinned r₀).potentialAt (F.grid.firstFace y) w z))
            (p.state w z:UnitTorusL2),
        ((reroute p r₁).state (w+θ • v) z:UnitTorusL2)⟫_ℂ).re / refValue y^2 := by
  let f := p.state w z
  let k := (reroute p r₁).state (w+θ • v) z
  let j := F.grid.firstFace y
  let D := θ⁻¹ • ((F.pinned r₁).potentialAt j (w+θ • v) z - (F.pinned r₀).potentialAt j w z)
  have he : (g.contact (reroute p r₁).bound (reroute p r₁).arc).fixedOp z f - (h.contact p.bound p.arc).fixedOp z f =
      (θ:ℂ) • (kineticJet v.2.1 f + D (f:UnitTorusL2)) := by
    rw [(reroute p r₁).expand g,p.expand h,
      show (F.pinned r₁).grid = F.grid from rfl,show (F.pinned r₀).grid = F.grid from rfl,
      add_sub_add_right_eq_sub,add_sub_add_comm,
      joint_kineticJet_eq h g,smul_add]
    congr 1
    change _ = (θ:ℂ) • (θ⁻¹ •
      (((F.pinned r₁).potentialAt j (w+θ • v) z - (F.pinned r₀).potentialAt j w z) (f:UnitTorusL2)))
    rw [Complex.coe_smul,smul_inv_smul₀ ht,ContinuousLinearMap.sub_apply]
  have hr := congrArg (fun u => (⟪u,(k:UnitTorusL2)⟫_ℂ).re) he
  have hc : (⟪(f:UnitTorusL2),e₀⟫_ℂ).re = (⟪e₀,(f:UnitTorusL2)⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  change (⟪_ - _,((reroute p r₁).state (w+θ • v) z:UnitTorusL2)⟫_ℂ).re =
    (⟪(θ:ℂ) • _,(k:UnitTorusL2)⟫_ℂ).re at hr
  rw [inner_sub_left,(reroute p r₁).symm g,show (h.contact p.bound p.arc).fixedOp z f = e₀
      from p.solves h z,Complex.sub_re,hc,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul] at hr
  change ((reroute p r₁).sample (w+θ • v) z - p.sample w z)/θ =
    -(⟪kineticJet v.2.1 f + D (f:UnitTorusL2),(k:UnitTorusL2)⟫_ℂ).re / refValue y^2
  rw [(reroute p r₁).state_value g,p.state_value h,← sub_div,sub_sub_sub_cancel_right,
    div_right_comm,← neg_sub,neg_div,show _ = θ*_ from hr,mul_div_cancel_left₀ _ ht]


end ShapeGauges
end Critical.Shield.Method.Vary
end