import PaperAlignment.ShapeSweepJetAverage
import Critical.AnnulusPointPrice
import Critical.TransitFreezeMotion

/-! The terminal observation is measured in the physical, heat-smoothed
coordinates. Its readout bound implies the required signed estimate by
integration on the product torus. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetReport : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

variable (p : (F.pinned r₀).Shot y) (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (F.grid.firstFace y)
local notation "ν" => (Measure.restrict ν₀ (E₀))
variable {U : (ℕ → Ω) → UnitTorusOperator} {D : ℝ}
open scoped ENNReal


theorem trend_meas
    (ha : ∀ n, (F.pinned (rₐ n)).Room (b n+θ n • v))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (hw : ∀ n, (b n).1 = w.1) (hv : v.1 = 0)
    (hc : Chord θ (fun n => (rₐ n).val) (fun n => (rᵦ n).val) r₀.val l)
    (hd : Chord θ (fun n => b n+θ n • v) b w v) (hj : F.grid.firstFace y ≤ F.grid.k) :
    AEStronglyMeasurable (potentialTrend h y v l) ν := by
  let j := F.grid.firstFace y
  let R (n : ℕ) (z : ℕ → Ω) :=
    (θ n)⁻¹ • ((F.pinned (rₐ n)).potentialAt j (b n+θ n • v) z -
      (F.pinned (rᵦ n)).potentialAt j (b n) z)
  have he (n) : AEStronglyMeasurable (R n) ν :=
    ((((F.pinned (rₐ n)).potential_meas j (b n+θ n • v)).sub
      ((F.pinned (rᵦ n)).potential_meas j (b n))).const_smul (θ n)⁻¹).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop he ?_
  have hw' (n) : (b n+θ n • v).1 = w.1 := by simp [hv,hw]
  filter_upwards [ae_restrict_of_ae (shape_velocity h ha hb hw' hw hc hd hj),
    ae_restrict_mem (h.safe_meas hj)] with z hz hs
  exact (hz hs).vel

private theorem sq_moment {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (hm : μ univ ≤ 1) {f : Z → ℂ} (hf : AEStronglyMeasurable f μ)
    {g : Z → ℝ} (he : ∀ᵐ z ∂μ, ‖f z‖^2 = g z)
    {D : ℝ} (hd : 0 ≤ D) (hc : eLpNorm f 128 μ ≤ ENNReal.ofReal D) : Integrable g μ ∧ (∫ z, g z ∂μ) ≤ D^2 := by
  have hh : eLpNorm f ((2:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal D := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num :
      ((2:ℕ):ℝ≥0∞) ≤ 128) hf).trans ?_
    exact (mul_le_of_le_one_right bot_le
      (ENNReal.rpow_le_one hm (by norm_num))).trans hc
  have hi : MemLp f ((2:ℕ):ℝ≥0∞) μ := ⟨hf,hh.trans_lt ENNReal.ofReal_lt_top⟩
  have hi' := hi.integrable_norm_pow (by decide)
  refine ⟨hi'.congr he,?_⟩
  rw [← integral_congr_ae he]
  have hx := pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hd hh) 2
  rw [hi.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)] at hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at hx
  have hp : 0 ≤ ∫ z, ‖f z‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),← Real.rpow_mul_natCast hp,
    inv_mul_cancel₀ (by norm_num : ((2:ℕ):ℝ) ≠ 0),Real.rpow_one] at hx
  exact hx

def Tested (v : Input) (l : ℝ) (U : (ℕ → Ω) → UnitTorusOperator) (D : ℝ) : Prop :=
  ∀ t, eLpNorm (fun z => Reading.report (c₀).positive
    (p.terminal h v (potentialTrend h y v l + U) z) t) 128 ν ≤ ENNReal.ofReal D

theorem report_square (hm : AEStronglyMeasurable (potentialTrend h y v l) ν)
    (hu : AEStronglyMeasurable U ν) (hd : 0 ≤ D) (hc : Tested p h v l U D) :
    IntegrableOn (p.square h v (potentialTrend h y v l + U)) (E₀) ν₀ ∧
    (∫ z in (E₀), p.square h v (potentialTrend h y v l + U) z ∂ν₀) ≤ D^2 := by
  let T := p.terminal h v (potentialTrend h y v l + U)
  have ht : AEStronglyMeasurable T ν := by
    have hb : StronglyMeasurable (c₀).b.V := by
      have hh := (F.pinned r₀).potential_meas (F.grid.firstFace y) w
      rw [funext (h.potential (F.grid.firstFace y))] at hh
      exact hh
    have hg := green_meas (c₀) hb
    have hi := insertion_meas (c₀) hb v.2.1
    exact (hg.aestronglyMeasurable.mul
      (hi.aestronglyMeasurable.add ((hm.add hu).mul hg.aestronglyMeasurable))).const_smul
        ((-((c₀).base^2)⁻¹ : ℝ):ℂ)
  refine point_energy (c₀) ht (.of_forall fun t => ?_)
  have hf : Continuous (fun X => Reading.report (c₀).positive X t) := by
    unfold Reading.report physicalHeatSmoothedKernel
    fun_prop
  have hn : (ν) univ ≤ 1 := (Measure.restrict_le_self _).trans measure_univ.le
  refine sq_moment hn (hf.comp_aestronglyMeasurable ht) (.of_forall fun z => ?_) hd (hc t)
  change ‖Reading.report (c₀).positive (T z) t‖^2 = _
  rw [Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg (c₀).positive.le _),power,mul_pow,← pow_mul]

end ShapeGauges
end Critical.Shield.Method.Vary
end
