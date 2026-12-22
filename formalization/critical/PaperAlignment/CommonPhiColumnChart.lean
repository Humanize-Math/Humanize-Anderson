import PaperAlignment.CommonPhiCover

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiColumnChartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

include hj in
theorem grid_subunit : (τ) ≤ 1 := by
  refine (a.grid.last _ hj).trans (Real.exp_le_one_iff.mpr ?_)
  have hp := q.setup.beta
  have hn := a.pos
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le) hn.le

theorem test_period (k : RareWeakPDETest) :
    ∃ M : ℕ, ∀ b : Window, (M:ℝ) ≤ b.L → b.t ≤ 1 →
      ∃ V : UnitTorusDomain, (V:UnitTorusL2) = b.view.adjoint k.asLp ∧
        b.t * ‖bareDomainOperator 1 V‖ ≤ TestingScale.energy k := by
  obtain ⟨M,hM⟩ := (eventually_support_subset_rareCenteredOpenCell
    tendsto_natCast_atTop_atTop k).exists
  refine ⟨M,?_⟩
  intro b hb ht
  have hs : tsupport k.value ⊆ rareCenteredOpenCell b.L := by
    intro x hx i hi
    have hu := hM hx i hi
    exact ⟨by linarith only [hu.1,hb],by linarith only [hu.2,hb]⟩
  obtain ⟨V,hV,_,he⟩ := b.probe k hs
  refine ⟨V,hV,?_⟩
  have hh := congrArg norm he
  rw [norm_smul,Real.norm_of_nonneg b.pos.le] at hh
  rw [hh]
  refine (b.lift_norm _).trans ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
  rw [norm_smul,Real.norm_of_nonneg b.pos.le]
  exact mul_le_of_le_one_left (norm_nonneg _) ht

include h hj z in
theorem delayed_graph (i : Fin (a.grid.tiles j).n) (u : ℕ) (hu : u+1 ≤ j)
    (V : UnitTorusDomain) {C : ℝ} (hC : (τ)*‖bareDomainOperator 1 V‖ ≤ C) :
    a.grid.t (j-(u+1)+1) * ‖bareDomainOperator 1 V‖ ≤ C/(1+q.setup.g)^u := by
  have hh := h.past_time hj z i u hu
  change a.grid.t (j-(u+1)+1) / (τ) = _ at hh
  have hp := a.grid.pos (j+1)
  have he : a.grid.t (j-(u+1)+1) = a.grid.t j/(1+q.setup.g)^u := by
    rw [← div_left_inj' hp.ne',hh,div_right_comm]
  have hg := q.setup.ratio
  rw [he,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (a.grid.step j hj).1
    (norm_nonneg _)).trans hC) (by positivity)

end PhiPlane
end Critical.Shield.Prescribed
