import PaperAlignment.CommonPhiVaryPrincipal

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix RollingNoise.Six
open scoped ContinuousMap
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j ≤ a.grid.k)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

open private average_square from PaperAlignment.CommonPhiCapAverage
open private jet_matrix from PaperAlignment.CommonPhiCapPair
local notation "D₀" => q.setup.potential/a.startTime
variable {u : Input} (g : PhiPlane a hₐ u) (hs : -s ∈ a.grid.arc j)
  {X R : ℝ} (p : a.Account X) (hR : 0 < R) (hR' : R ≤ 1)
  (hw : RollingNoise.Box.Fits R h.toPosition.indexScale)
  (hu : RollingNoise.Box.Fits R g.toPosition.indexScale)

include p hR hR' hw hu in
theorem fee :
    let M := Position.charge X g.toPosition h.toPosition
    Integrable M (P₀) ∧ (∫ z, M z ∂P₀) ≤ |X^7| * dist u w := by
  intro M
  obtain ⟨hi,hb⟩ := Position.charge_second p g.toPosition h.toPosition hR hR' hu hw
  have hm : Measurable M :=
    measurable_const.add (measurable_const.mul
      (((φ.measurable_sample (Seed.copy W 0) g.toPosition.data.i.ε).sub
        (φ.measurable_sample (Seed.copy W 0) h.toPosition.data.i.ε)).norm))
  have hi' : Integrable M P₀ :=
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  refine ⟨hi',le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,sq_abs,←pow_mul]
  exact (average_square hi' hi).trans hb

theorem principal_step :
    principal (g.stage j).ref = principal (h.stage j).ref + (1:ℝ) • Lens.jet (u.2.1-w.2.1) := by
  obtain ⟨hg,he⟩ := h.allowed.phiSymbol hₐ j
  obtain ⟨hg',he'⟩ := g.allowed.phiSymbol hₐ j
  rw [one_smul,← sub_eq_iff_eq_add']
  ext f : 1
  rw [ContinuousLinearMap.sub_apply,principal_apply,principal_apply,stage,stage,he',he]
  exact jet_matrix u.2.1 w.2.1 hg' hg (Lens.lift f)

def price (a : Gauge W φ m B n) (X s σ : ℝ) (f : UnitTorusL2) :=
  Scalar.price (time s) σ f * (time s/δ₀) *
    (8 * (1+(1+time s*(q.setup.potential/a.startTime))/δ₀) +
    Real.exp (Gauge.historyExponent m*n) * |X^7| * (time s/δ₀))

include p hR hR' hw hu in
theorem fixed_average (hσ : 0 < σ) (f : UnitTorusL2) :
    dist ((g.exposure hj hs).average (Seed.product P) σ f)
      ((h.exposure hj hs).average (Seed.product P) σ f) ≤ price a X s σ f * dist u w := by
  let M := Position.charge X g.toPosition h.toPosition
  let Y := Real.exp (Gauge.historyExponent m*n)
  let A := Scalar.price (time s) σ f * (time s/δ₀)
  let B := 8 * (1+(1+time s*(D₀))/δ₀)
  let F (z : ℕ → Ω) := A * (B * dist u w + Y * M z * (time s/δ₀))
  have ht := time_pos s
  have hδ := mul_pos (show (0:ℝ)<10 by norm_num) q.setup.pos
  have hv := q.setup.bound
  have hp := a.startTime_pos
  have ha : 0 ≤ A := by unfold A Scalar.price; positivity
  obtain ⟨hi,hb⟩ := h.fee g p hR hR' hw hu
  have hF : Integrable F (P₀) :=
    ((integrable_const _).add ((hi.const_mul Y).mul_const _)).const_mul _
  have hx := (g.exposure hj hs).integrable f (Seed.product P) hσ
  have hy := (h.exposure hj hs).integrable f (Seed.product P) hσ
  rw [dist_eq_norm,Exposure.average,Exposure.average,← integral_sub hx hy]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hx.sub hy).norm hF ?_).trans ?_)
  · intro z
    have hh := (h.exposure hj hs).secant_cost (g.exposure hj hs) z f hσ one_ne_zero
      (h.principal_step (j:=j) g) (h.allowed.phiBounded hₐ hj (restore W z))
      (M:=Y * M z) (by rw [abs_one,one_mul]; exact Position.phiCoversHistory p g.toPosition h.toPosition hₐ hj (restore W z))
    rw [div_one] at hh
    change ‖(g.exposure hj hs).detector σ f z - (h.exposure hj hs).detector σ f z‖ ≤ F z
    rw [Real.norm_eq_abs]
    refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) ha)
    have hk : ‖kinetic (u.2.1-w.2.1)‖ ≤ dist u w := Position.kinetic_dist
    rw [mul_right_comm 8]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  unfold F price A B
  rw [integral_const_mul,integral_add (integrable_const _) ((hi.const_mul Y).mul_const _),
    integral_const,measureReal_univ_eq_one,one_smul,integral_mul_const,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) (by positivity))) ha).trans_eq ?_
  unfold A
  ring

end PhiPlane
end Critical.Shield.Prescribed
