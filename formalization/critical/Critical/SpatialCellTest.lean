import Critical.SpatialCellCost

/-! Operator form of the local test, for both orientations of a
heat multiplier and a screened resolvent. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

open ShortTest.ShortAt
variable {c : ℝ} {y : Contact (Space Ω) β}

theorem op_unit (R : UnitTorusOperator) (hK : 0 ≤ K)
    (h : ∀ u : UnitTorusL2, ‖u‖ ≤ 1 → ‖R u‖ ≤ K) : ‖R‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK ?_
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have h₀ := norm_pos_iff.mpr hu
  have hn : ‖((‖u‖⁻¹:ℝ):ℂ)‖ = ‖u‖⁻¹ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he := h (((‖u‖⁻¹:ℝ):ℂ) • u)
    (by rw [norm_smul,hn,inv_mul_cancel₀ h₀.ne'])
  rw [map_smul,norm_smul,hn,inv_mul_le_iff₀ h₀,mul_comm] at he
  exact he

def CellTest (a : HeatSymbol) (R : UnitTorusOperator) (τ w c K : ℝ) :=
  ∀ r : ℝ, c*w^2 ≤ r → r ≤ w^2 → ∀ v : ℝ, 0 < v → τ ≤ v^2 → v ≤ w →
    ∀ x : UnitTorus, ∀ E : Set UnitTorus, ∀ hE : MeasurableSet E,
      E ⊆ Metric.closedBall x v →
      ‖cellProject E hE * R * heat a r‖ ≤ K*v^2*(w/v)^(1/4:ℝ)

theorem CellTest.dual {a : HeatSymbol} {R : UnitTorusOperator} (h : CellTest a R τ w c K)
    (hR : R.adjoint = R) (hr : c*w^2 ≤ r) (ht : r ≤ w^2) (hv : 0 < v)
    (hb : τ ≤ v^2) (hu : v ≤ w) {E : Set UnitTorus} (hE : MeasurableSet E)
    (hx : E ⊆ Metric.closedBall x v) :
    ‖heat a r * R * cellProject E hE‖ ≤ K*v^2*(w/v)^(1/4:ℝ) := by
  have hf : (heat a r).adjoint = heat a r := by
    ext f : 1
    apply ext_inner_right ℂ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_left,heat_symm]
  have he (A B : UnitTorusOperator) : (A*B).adjoint = B.adjoint*A.adjoint :=
    ContinuousLinearMap.adjoint_comp _ _
  rw [← ContinuousLinearMap.adjoint.norm_map,he,he,hR,cellProject_adjoint,hf,← mul_assoc]
  exact h r hr ht v hv hb hu x E hE hx

def Heating (Z : Type) [MeasurableSpace Z] (β c ξ A : ℝ) :=
  ∀ {w}, Small w →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z β) (z : Z),
    y.a = matrixHeat G hG → y.S = w^2 → Prepared (y.b.V z) w Method.heatCost →
    ∀ t, c*w^2 ≤ t → t ≤ w^2 →
    ∀ u : UnitTorusL2, ‖u‖ ≤ 1 → Top y.b z (y.G z (heat y.a t u)) w ξ A

theorem Channel.cell_test (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Threshold o q ξ) (ht : Modest o q ξ H (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (he : GoodAt a W₀ j t p H z)
    (hy : Frozen a j (Real.exp t) y)
    (top : Heating (Space Ω) β c ξ A) :
    CellTest y.a (y.G z) a.τ (Real.exp t) c (cellCost o q A ξ H) := by
  intro r hr hr' v hv hb hu x E hE hx
  have hn := cellCost_nn o q hA ξ H
  refine op_unit _ (by positivity) ?_
  intro u hU
  have hw := h.small.shrink h.pos (by linarith only [h.pos])
  have hh := top hw hG y z (hy.symbol.trans h.symbol) hy.time (hy.ready z) r hr hr' u hU
  rw [hy.phase] at hh
  exact h.cell p ht hi hA he hh hv hb hu hE hx

end Critical.Shield.Spatial
