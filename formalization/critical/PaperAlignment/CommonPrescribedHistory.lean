import PaperAlignment.CommonPrescribedMask
import Critical.MeterManySteps

/-! The kinetic part enters the history recurrence once. The exponent
is independent of the prescribed reference and the test functions. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)
namespace Allowed
open Tangent Method
open scoped ContinuousMap
open Gauge (amplification amplification_nonneg gateRate gateRate_nonneg historyExponent)
variable (hₐ : matrixCube Gₐ (1/8)) {L' : ℝ} {y : State}
  (h : Allowed a L x) (g : Allowed a L' y) {j : ℕ} (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "α₀" => matrixHeat Gₐ hₐ

theorem evolve (k : ℕ) :
    ((h.strip hₐ).pre (k+1)).V z = ((h.strip hₐ).pre k).V z + a.update k (h.mask hₐ k z) := by
  let f := m.rawRule W a.grid α₀ ⌊n⌋₊
  let hn := a.rolling_good.2.1.1
  let b := ((f.flow a.grid hn h.base).layer h.base k).start
  let T := Screen.CutHeat.operator (div_pos (a.grid.pos (k+1)) (sq_pos_of_pos hn))
    (Seed.χ_measurable (a.grid.t (k+1))) (Seed.χ_range (a.grid.t (k+1)))
  change _ = b.V z + Screen.correction q.setup.M (a.grid.t (k+1)) T
    (Screen.multiplication (f.m k b z))
  rw [← f.change a.grid hn h.base k z]
  rfl

include hj in
theorem update_scaled {η : ℝ} (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖((h.strip hₐ).pre j).V z - ((g.strip hₐ).pre j).V z‖ ≤ η) :
    ‖a.update j (h.mask hₐ j z) - a.update j (g.mask hₐ j z)‖ ≤ amplification m * η := by
  let L := switch_exists.choose
  have hh := switch_exists.choose_spec
  have hl : 0 ≤ L := hh.1.le
  let T := Screen.CutHeat.operator
    (div_pos (a.grid.pos (j+1)) (sq_pos_of_pos a.rolling_good.2.1.1))
    (Seed.χ_measurable τ) (Seed.χ_range τ)
  have he := (norm_nonneg _).trans hv
  have ht := a.grid.pos (j+1)
  have hM := q.setup.nonneg
  have hf : ‖T‖ ≤ 1 :=
    (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos a.rolling_good.2.1.1))
      (by positivity : 0 < Real.sqrt τ/20) (χ_measurable _) (χ_range _) (χ_inner ht)).contract
  have h₁ := multiplication_variation (h.mask hₐ j z) (g.mask hₐ j z)
    (mul_nonneg (mul_nonneg (gateRate_nonneg m hl) ht.le) he)
    (mask_scaled hₐ h g hj z hl hh.2 hk hv)
  refine (correction_variation q.setup.M τ T (Screen.multiplication (h.mask hₐ j z))
    (Screen.multiplication (g.mask hₐ j z))).trans
      ((mul_le_mul ?_ h₁ (norm_nonneg _) (by positivity : 0 ≤ q.setup.M/τ)).trans_eq ?_)
  · rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans
      (mul_le_of_le_one_right (by positivity) hf)
  · change q.setup.M/τ * (gateRate m L*τ*η) = q.setup.M * gateRate m L * η
    field_simp
    ring

theorem history_scaled (hj : j ≤ a.grid.k) {η : ℝ} (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖h.base.V z - g.base.V z‖ ≤ η) :
    ‖((h.strip hₐ).pre j).V z - ((g.strip hₐ).pre j).V z‖ ≤ (1+amplification m)^j * η := by
  have hη := (norm_nonneg _).trans hv
  have hA := amplification_nonneg m
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact hv
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj)
    have h₁ : ‖x.2.2-y.2.2‖*a.reserve ≤ (1+amplification m)^k * η :=
      hk.trans (le_mul_of_one_le_left hη (one_le_pow₀ (le_add_of_nonneg_right hA)))
    have ht := update_scaled hₐ h g hj z h₁ hh
    rw [h.evolve hₐ z,g.evolve hₐ z,add_sub_add_comm,pow_succ',mul_assoc,add_mul (1:ℝ),one_mul]
    exact (norm_add_le _ _).trans (add_le_add hh ht)

theorem history_exp (hj : j ≤ a.grid.k) {η : ℝ} (hk : ‖x.2.2-y.2.2‖*a.reserve ≤ η)
    (hv : ‖h.base.V z - g.base.V z‖ ≤ η) :
    ‖((h.strip hₐ).pre j).V z - ((g.strip hₐ).pre j).V z‖ ≤
      Real.exp (historyExponent m*n) * η := by
  refine (history_scaled hₐ h g z hj hk hv).trans
    (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans hv))
  have hA := amplification_nonneg m
  have he : 1+amplification m ≤ Real.exp (amplification m) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,historyExponent,mul_assoc,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans a.grid.count) hA

#print axioms history_exp
end Allowed
end Critical.Shield.Prescribed
