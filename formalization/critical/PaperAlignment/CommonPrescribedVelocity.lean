import PaperAlignment.CommonPrescribedSpeed

/-! The velocities from the shooting equations stay inside a
single exponential envelope. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedVelocityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent Tangent.Match Lifts Tangent.Radii

private theorem mass_speed {θ u : ℝ} (p : Fit n n θ) (hn : 8 ≤ n)
    (hu : |u| * Tangent.Radii.radius n n θ 0 ^ 2 ≤ 2*n) : |u| ≤ Real.exp (4*n) := by
  have hn' := zero_lt_one.trans p.positive
  have h₀ := (p.brackets (Nat.zero_le _)).1
  rw [p.time_zero] at h₀
  have h₁ : Real.exp (-n)/2 ≤ Tangent.Radii.radius n n θ 0 :=
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (le_add_of_nonneg_right (div_nonneg (Real.log_nonneg p.positive.le) (by norm_num))))
      (by norm_num)).trans h₀
  have h₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
    (abs_nonneg u)).trans hu
  rw [div_pow,Real.exp_neg,inv_pow] at h₂
  have h₃ : |u| ≤ (8*n)*Real.exp n ^ 2 := by
    field_simp at h₂
    rw [div_le_iff₀ (by positivity)] at h₂
    linarith only [h₂]
  have h₄ : 8*n ≤ Real.exp n ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hn hn'.le).trans ?_
    rw [sq]
    exact mul_self_le_mul_self hn'.le (by linarith only [Real.add_one_le_exp n])
  refine h₃.trans ((mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)).trans_eq ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add]
  norm_num
  ring_nf

theorem velocity_bound {T : Readings MatrixData} {C d θ : ℝ} {Y : Velocity MatrixData}
    (c : Chain T C d n θ x.2.1) (e : Ends T C d n θ x.2.1 Y)
    (hn : 8 ≤ n) (hu : Tangent.cost C + C ≤ n) (hm : 184*(1+C) ≤ n) :
    speed x (velocity n θ Y) ≤ Real.exp (4*n) := by
  let v := velocity n θ Y
  let g := x.2.1
  have hg : 0 < g := c.pos
  have hC := c.regime.ready.constant
  have hk : 0 ≤ Tangent.cost C := by unfold Tangent.cost; positivity
  have hp := Real.rpow_le_one_of_one_le_of_nonpos c.regime.ready.large
    (by norm_num : (-1/200:ℝ) ≤ 0)
  have he : g ≤ 1 := (c.regime.weak c.pos c.coupling).trans
    (Real.rpow_le_one_of_one_le_of_nonpos c.regime.ready.large (by norm_num))
  have hq : (g^2)^2 ≤ g := (pow_le_of_le_one (sq_nonneg g)
    (pow_le_one₀ hg.le he) (by decide : (2:ℕ) ≠ 0)).trans
      (pow_le_of_le_one hg.le he (by decide : (2:ℕ) ≠ 0))
  have hs : |v.2.1|/g ≤ n := by
    have hh := abs_sub (v.2.1+d*(g^2)^2) (d*(g^2)^2)
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (sq_nonneg (g^2))] at hh
    rw [div_le_iff₀ hg]
    refine hh.trans ((add_le_add (e.noise.trans
      (mul_le_of_le_one_right (mul_nonneg hk (sq_nonneg _)) hp))
      (mul_le_mul_of_nonneg_right c.estimates.lead (sq_nonneg _))).trans ?_)
    rw [← add_mul]
    exact mul_le_mul hu hq (sq_nonneg _) (by linarith only [hn])
  have ht : ‖v.2.2‖ ≤ n := e.matrix.trans
    ((mul_le_of_le_one_right (by positivity) hp).trans
      ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hg.le he)).trans hm))
  have h₁ : n ≤ Real.exp (4*n) := by linarith only [Real.add_one_le_exp (4*n),hn]
  exact max_le ((by linarith only [hn] : (1:ℝ) ≤ n).trans h₁)
    (max_le (mass_speed c.schedule hn e.scalar) (max_le (hs.trans h₁) (ht.trans h₁)))

#print axioms velocity_bound
end Critical.Shield.Prescribed
