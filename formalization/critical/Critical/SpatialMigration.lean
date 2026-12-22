import Critical.SpatialScaling

/-! A consecutive pair of observed faces consists of one heat
increment and one bounded insertion. -/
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
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {Y Y' : Contact (Space Ω) β}

def insertion (a : Course (Space Ω) m) (j : ℕ) (w : ℝ) (z : Space Ω) :=
  ((w^2:ℝ):ℂ) • ((a.pre (j+1)).V z - (a.pre j).V z)

theorem migrate (h : Frozen a j s Y) (h' : Frozen a (j+1) t Y')
    (hs : 0 < s) (ht : s ≤ t) (hw : 0 < w) (z : Space Ω) :
    ∃ B : UnitTorusOperator, ‖B‖ ≤ 4*(s/w)^(-2:ℝ) ∧
    ∀ u : UnitTorusDomain, scaled w (Y'.T z) u = scaled w (Y.T z) u -
      (heat a.a (s^2/4) * B * heat a.a (s^2/4)) (u:UnitTorusL2) +
      insertion a j w z (u:UnitTorusL2) := by
  obtain ⟨B,hB,hb⟩ := bridge_middle a.a hw (sq_pos_of_pos hs)
    (pow_le_pow_left₀ hs.le ht 2)
  rw [Real.sqrt_sq hs.le] at hB
  refine ⟨B,hB,?_⟩
  intro u
  have he : Screen.corr a.a (s^2) = Y.a.L Y.s := by
    rw [← h.time,← h.symbol,Y.corr_eq]
  have he' : Screen.corr a.a (t^2) = Y'.a.L Y'.s := by
    rw [← h'.time,← h'.symbol,Y'.corr_eq]
  rw [scaled,scaled,Contact.T,Contact.T,LinearMap.smul_apply,LinearMap.smul_apply,
    screened_apply,screened_apply,Sample.apply,Sample.apply,Y.principal,Y'.principal,
    ← hb,he,he',insertion,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,h.phase,h'.phase,h.symbol,h'.symbol,
    smul_sub,smul_sub,smul_add,smul_add,smul_add,smul_add]
  abel

theorem frozen_adj (y : Contact Z β) (z : Z) : (y.G z).adjoint = y.G z := by
  ext u : 1
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (y.a.sym_screen y.s y.b y.G y.inverse z u v).symm

end Critical.Shield.Spatial
