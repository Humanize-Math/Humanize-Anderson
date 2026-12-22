import Critical.SpatialForcing
import Critical.AlarmEndPhysical
import Critical.ShortLiftGrow

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance TransitSparseIncomingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance TransitSparseIncomingProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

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


/-- Heat at one sixteenth of the observation time, normalized as an
L² source rather than a probability density. -/
def heatAtom (t : ℝ) (x : UnitTorus) : UnitTorusL2 :=
  ((Real.exp t ^ 2 : ℝ):ℂ) • physicalHeatVector (L:=1) (Force.peeling t) x

theorem heatAtom_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, Real.exp t ≤ 1 → ∀ x : UnitTorus, ∀ᵐ y ∂ν,
      ‖heatAtom t x y‖ ≤ C / Real.exp t ^ 2 * Real.exp (-2*(dist x y/Real.exp t)) := by
  obtain ⟨C,hC⟩ := Force.heat_bound 1
  have hc := (hC (x := 0) (Real.exp_zero.le)).large
  refine ⟨C,zero_le_one.trans hc,?_⟩
  intro t ht x
  have hw := Real.exp_pos t
  filter_upwards [Lp.coeFn_smul ((Real.exp t ^ 2 : ℝ):ℂ)
    (physicalHeatVector (L:=1) (Force.peeling t) x),
    eventuallyEq_physicalHeatVector (Force.peeling t) x] with y hy he
  rw [heatAtom,hy,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),he]
  refine (mul_le_mul_of_nonneg_left ((hC ht).bound x y) (sq_nonneg _)).trans ?_
  rw [← mul_assoc,show Real.exp t ^ 2 * (C/Real.exp t ^ 4) = C/Real.exp t^2 by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg dist_nonneg hw.le)))
    (div_nonneg (zero_le_one.trans hc) (sq_nonneg _))

theorem heatAtom_top (Z : Type) [MeasurableSpace Z] (hd : 0 < β) :
    ∃ ξ A : ℝ, 0 < ξ ∧ 0 ≤ A ∧ ∀ {t}, Small (Real.exp t) →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z β) (z : Z),
      y.a = matrixHeat G hG → y.S = Real.exp t^2 → Prepared (y.b.V z) (Real.exp t) Method.heatCost →
      ∀ x, Top y.b z (y.G z (heatAtom t x)) (Real.exp t) ξ A := by
  obtain ⟨C,hC,hc⟩ := heatAtom_decay
  obtain ⟨ξ,A,hξ,hA,h⟩ := top_forcing Z hd hC
  refine ⟨ξ,A,hξ,hA,?_⟩
  intro t ht G hG y z he hs hp x
  refine h ht hG y z he hs hp _ ?_
  filter_upwards [hc ht.unit x] with u hu
  refine hu.trans (mul_le_of_le_one_right (by positivity) ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (div_nonneg dist_nonneg ht.pos.le))

theorem heatAtom_weight {κ : ℝ} (hk : 0 < κ) (hh : 2*Real.pi*κ ≤ 2/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, Real.exp t ≤ 1 → ∀ x : UnitTorus,
      ‖Decay.weight (-radial x (Real.exp t) κ) (heatAtom t x)‖ ≤ C := by
  obtain ⟨D,hD,hd⟩ := heatAtom_decay
  obtain ⟨U,hU,hu⟩ := weighted_integral (show (0:ℝ) < 1 by norm_num)
  refine ⟨U*(D*Real.exp κ),by positivity,?_⟩
  intro t ht x
  have hw := Real.exp_pos t
  refine (hu hw (by positivity : 0 ≤ D/Real.exp t^2*Real.exp κ) x _ ?_).trans_eq
    (by field_simp; ring)
  filter_upwards [hd ht x,torusMultiplication_coe
    (unitTorusExponentialWeight (-radial x (Real.exp t) κ)) (heatAtom t x)] with y hy he
  rw [Decay.weight,he,norm_mul]
  change ‖(Real.exp ((-radial x (Real.exp t) κ) y):ℂ)‖ * _ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_assoc (D/Real.exp t^2),← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [Contact.radial_left hw ht hk hh x y])) (by positivity)

theorem heatAtom_solution (Z : Type) [MeasurableSpace Z] (hd : 0 < β) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {t}, Small (Real.exp t) →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z β) (z : Z),
      y.a = matrixHeat G hG → y.S = Real.exp t^2 → Prepared (y.b.V z) (Real.exp t) Method.heatCost →
      ∀ x, ‖Decay.weight (-radial x (Real.exp t) κ) (y.G z (heatAtom t x))‖ ≤
        C * Real.exp t^2 := by
  obtain ⟨κ,hκ,hk,_,hg⟩ := Contact.weighted_green (Ω := Z) hd
    (by unfold Method.heatCost; positivity : 0 ≤ Method.heatCost) (by norm_num : (0:ℝ) < 2)
  obtain ⟨C,hC,hc⟩ := heatAtom_weight hκ hk
  refine ⟨κ,2/β*C,hκ,by positivity,?_⟩
  intro t ht G hG y z he hs hp x
  refine (ShortTest.ShortAt.Probe.grow
    (hg ht.pos ht.unit ht.pi hG y z he hs hp) x _).trans ?_
  exact (mul_le_mul_of_nonneg_left (hc ht.unit x) (by positivity)).trans_eq (by ring)

end Critical.Shield.Spatial
