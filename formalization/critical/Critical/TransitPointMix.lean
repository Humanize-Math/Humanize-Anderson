import Critical.TransitPointWarm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointMixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


def initialWeight (M : ℝ) := a.S^3 / a.base^2 * b.base^2 * M^2
def tailWeight (M E : ℝ) := a.S^3 / a.base^2 * b.base^2 * (E*(2*M+E))
def updateWeight (F : ℝ) := a.S^3 / a.base^2 * F^2

private theorem three (v w t : ℝ) :
    (v + w + t)^2 ≤ 3 * (v^2 + w^2 + t^2) := by
  nlinarith only [sq_nonneg (v-w),sq_nonneg (w-t),sq_nonneg (v-t)]

variable {τ M E F : ℝ} {hτ : 0 < τ}

theorem point_mix (he : a.b.ref.D = b.b.ref.D)
    (h : ∀ x, leg a b z hτ M E F x)
    (v : State) (V U : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    let T := sandwich b z v U
    power a (sandwich a z v V) x ≤
      3 * (initialWeight a b M ^ 2 * energy hτ T +
      tailWeight a b M E ^ 2 * ‖T‖^2 + updateWeight a F ^ 2 * ‖V-U‖^2) := by
  intro T
  have hp := a.positive
  have hb := sq_pos_of_pos a.base_pos
  have hk : 0 ≤ energy hτ T := integral_nonneg (fun _ => sq_nonneg _)
  let n := ‖physicalHeatSmoothedKernel (warm_pos a.positive) (sandwich a z v V) x‖
  have hl : a.S^3 * n ≤ initialWeight a b M * Real.sqrt (energy hτ T) +
      tailWeight a b M E * ‖T‖ + updateWeight a F * ‖V-U‖ := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
      (kernel_restart a b z he h v V U x) (show 0 ≤ a.S^3/a.base^2 by positivity)).trans_eq ?_)
    · change _ = _ * (a.base^2 * n)
      field_simp; ring
    · unfold initialWeight tailWeight updateWeight T
      ring
  have hu := (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hp.le 3) (norm_nonneg _)) hl 2).trans
    (three _ _ _)
  rw [mul_pow,← pow_mul,show 3*2 = (6:ℕ) by decide,
    mul_pow (initialWeight _ _ _), Real.sq_sqrt hk, mul_pow (tailWeight _ _ _ _),
    mul_pow (updateWeight _ _)] at hu
  exact hu

def Cost (μ : Measure Y) (f : Y → ℝ) (K : ℝ) : Prop :=
  Integrable f μ ∧ (∫ z, f z ∂μ) ≤ K^2

private theorem point_combine {μ : Measure Y} {g i j f : Y → ℝ} {a b c K L H D : ℝ}
    (hi : Cost μ i K) (hj : Cost μ j L) (hg : Cost μ g H)
    (hf : AEStronglyMeasurable f μ) (hn : ∀ z, 0 ≤ f z)
    (he : ∀ᵐ z ∂μ, f z ≤ 3*(a^2*i z + b^2*j z + c^2*g z))
    (hD : 3*(a^2*K^2 + b^2*L^2 + c^2*H^2) ≤ D^2) :
    Cost μ f D := by
  have ha := hi.1.const_mul (a^2)
  have hb := hj.1.const_mul (b^2)
  have hc := hg.1.const_mul (c^2)
  have hab : Integrable (fun z => a^2*i z+b^2*j z) μ := ha.add hb
  have hd : Integrable (fun z => 3*(a^2*i z+b^2*j z+c^2*g z)) μ :=
    (hab.add hc).const_mul 3
  have hs : Integrable f μ :=
    hd.mono' hf (he.mono fun z hz => (Real.norm_of_nonneg (hn z)).le.trans hz)
  refine ⟨hs,(integral_mono_ae hs hd he).trans ?_⟩
  rw [integral_const_mul,integral_add hab hc,integral_add ha hb,
    integral_const_mul,integral_const_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hi.2 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hj.2 (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left hg.2 (sq_nonneg _))) (by norm_num)).trans hD

theorem point_cost {μ : Measure Y} {V U : Y → UnitTorusOperator} {v : State}
    {K R H D : ℝ} (he : a.b.ref.D = b.b.ref.D)
    (h : ∀ᵐ z ∂μ, ∀ x, leg a b z hτ M E F x)
    (hm : AEStronglyMeasurable (fun z => sandwich a z v (V z)) μ)
    (hi : Cost μ (fun z => energy hτ (sandwich b z v (U z))) K)
    (hr : Cost μ (fun z => ‖sandwich b z v (U z)‖^2) R)
    (hd : Cost μ (fun z => ‖V z-U z‖^2) H)
    (hb : 3*(initialWeight a b M ^ 2*K^2 + tailWeight a b M E ^ 2*R^2 +
      updateWeight a F ^ 2*H^2) ≤ D^2) (x : UnitTorus × UnitTorus) :
    Cost μ (fun z => power a (sandwich a z v (V z)) x) D := by
  refine point_combine hi hr hd ?_ (fun _ => mul_nonneg (by positivity) (sq_nonneg _))
    (h.mono fun z hz => point_mix a b z he hz v (V z) (U z) x) hb
  have hc : Continuous (fun T => power a T x) := by
    change Continuous (fun T : UnitTorusOperator =>
      a.S^6 * ‖⟪physicalHeatVector (L := 1) (warm_pos a.positive) x.1,
        T (physicalHeatVector (warm_pos a.positive) x.2)⟫_ℂ‖^2)
    fun_prop
  exact hc.comp_aestronglyMeasurable hm

end Gauge.Shot
end Critical.Shield.Method.Vary
