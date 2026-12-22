import Critical.AlarmBridgeProfile
import Critical.AlarmBridgeFinish

/-! Pair the two screened vectors only after heat smoothing at
the insertion scale. The exponentially small probability leaves
room for the complete fourth-moment cost. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace MassRay
variable (b : MassRay W φ m B N) {c v : ℝ} {k : ℕ}

open Trajectory.Chart

variable (norms : Collar.normalized m) {a : ℝ}
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))

theorem charge_smooth (hm : |b.margin| ≤ 2*β/1000) (hn : 1 ≤ N) (hs : 4 ≤ β*N) (ha : 0 ≤ a)
    (hc : |c| ≤ 2*Real.exp (2*N)) (hv : |v| ≤ 2*Real.exp (2*N))
    (h₁ : b.tested c) (h₂ : b.tested v) (he : b.rows c v a)
    (hc' : b.smoothFourth c) (hv' : b.smoothFourth v) (hne : v ≠ c) :
    |((factor β N)⁻¹)^2 * (∫ z, (b.slice norms).response.feedback c v z ∂μ₀)| ≤
      (b.r.k:ℝ) * (3*q.setup.M*(N^a*Real.exp (-(β/4)*N))*Reset.fourthFee β N) * |v-c| := by
  let h := (b.slice norms).response
  let Φ := smoothAt b.r b.start.good.2.1.1
  let D (k : ℕ) := b.r.t (k+1)*(N^a*Real.exp (-(β/4)*N))*|v-c|
  let H := (factor β N)^2 * Reset.fourthFee β N
  let cost := fun k => insertMajorant (Φ k) (b.mask v k) (b.mask c k) (h.u c) (h.u v)
    (D k) H q.setup.M (b.r.t (k+1))
  have hk : 0 < factor β N :=
    cutoffGreenSymbol_pos (RealAxis.HeatSymbol.time_pos (β*N)) zero_lt_one
  have hp := zero_lt_one.trans_le hn
  have hi (k : ℕ) (hK : k ∈ Finset.range b.r.k) :
      LayerMoment μ₀ (Φ k) (b.mask v k) (b.mask c k) (h.u c) (h.u v) (D k) H := by
    have hu := hc' k (Finset.mem_range.mp hK)
    have hw := hv' k (Finset.mem_range.mp hK)
    have hb := b.small_energy norms hm hn hs ha hc hv h₁ h₂ he (Finset.mem_range.mp hK)
    refine ⟨?_,?_,hu.spatial,hw.spatial,hb.1,hu.random,hw.random,hb.2,hu.high,hw.high⟩
    · exact mul_pos (mul_pos (b.r.pos _) (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _)))
        (abs_pos.mpr (sub_ne_zero.mpr hne))
    · exact mul_pos (sq_pos_of_pos hk) (Real.exp_pos _)
  have he' (k : ℕ) : ∀ᵐ z ∂μ₀, k ∈ Finset.range b.r.k →
      |b.bill norms c v k z| ≤ cost k z := by
    by_cases hK : k ∈ Finset.range b.r.k
    · filter_upwards [(hi k hK).pairing q.setup.M (b.r.t (k+1))] with z hz
      exact fun _ => hz
    · exact .of_forall fun _ h' => (hK h').elim
  have hj : ∀ k ∈ Finset.range b.r.k, Integrable (cost k) μ₀ :=
    fun k hK => (hi k hK).int _ _
  have bound : |∫ z, (b.slice norms).response.feedback c v z ∂μ₀| ≤
      ∑ k ∈ Finset.range b.r.k, |q.setup.M/b.r.t (k+1)| * (3*D k*H) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_finset_sum _ hj) ?_).trans ?_
    · filter_upwards [ae_all_iff.mpr he'] with z hz
      rw [Real.norm_eq_abs,b.bill_eq norms hc hv]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hK => hz k hK))
    · rw [integral_finset_sum _ hj]
      exact Finset.sum_le_sum (fun k hK => (hi k hK).bound _ _)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq ?_
  have eq (k : ℕ) : |q.setup.M/b.r.t (k+1)| * (3*D k*H) =
      3*q.setup.M*(N^a*Real.exp (-(β/4)*N))*H*|v-c| := by
    have ht := b.r.pos (k+1)
    rw [abs_of_nonneg (div_nonneg q.setup.nonneg ht.le)]
    unfold D
    field_simp
    ring
  simp_rw [eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold H
  field_simp
  ring

private theorem fee (q : Plan β) (a : ℝ) :
    ∀ᶠ N in atTop, q.setup.loss.K*N *
      (3*q.setup.M*(N^a*Real.exp (-(β/4)*N))*Reset.fourthFee β N) ≤ 1/8 := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1+a) (β/8)
    (div_pos q.beta (by norm_num))).const_mul (3*q.setup.loss.K*q.setup.M)
  rw [mul_zero] at hh
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hh.eventually (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with N hn he
  rw [Real.rpow_add hn,Real.rpow_one] at he
  unfold Reset.fourthFee
  rw [mul_assoc (3*q.setup.M),mul_assoc (N^a),← Real.exp_add,
    show -(β/4)*N+β/8*N = -(β/8)*N by ring]
  exact (le_of_eq (by ring)).trans he

def verified (c : ℝ) : Prop :=
  |c| ≤ 2*Real.exp (2*N) ∧ b.tested c ∧ b.smoothFourth c

theorem prepared (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ N in atTop, ∀ (b : MassRay W φ m B N) {c : ℝ},
      |b.margin| ≤ 2*β/1000 → b.verified c →
      (∀ᶠ v in 𝓝[≠] c, b.verified v ∧ b.rows c v a) →
      ∀ norms : Collar.normalized m, (b.slice norms).response.responsive
        (Seed.product P : Measure (ℕ → Ω)) (factor β N) c := by
  filter_upwards [fee q a,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4/β)] with N he hn hl
  intro b c hm hc hr norms
  have hh : 4 ≤ β*N := by rw [mul_comm]; exact (div_le_iff₀ q.beta).mp hl
  have hp := zero_lt_one.trans_le hn
  have hM := q.setup.nonneg
  have hf : 0 < Reset.fourthFee β N := Real.exp_pos _
  apply Filter.Eventually.mono (hr.and self_mem_nhdsWithin)
  rintro v ⟨⟨hv,hw⟩,hne⟩
  exact (b.charge_smooth norms hm hn hh ha hc.1 hv.1 hc.2.1 hv.2.1 hw hc.2.2 hv.2.2 hne).trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right b.r.count (by positivity)).trans he) (abs_nonneg _))

end MassRay
end Critical.Shield.Method.Vary

