import Critical.AnnulusFreeGradientTwinInsert
import PaperAlignment.PowerMarkedTape
import PaperAlignment.PowerMarkedFace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


open Spatial.Fourth RealAxis.HeatSymbol

open Alarm.OffBall.Collar

theorem marked_bound (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖markedColumn a z x‖ ≤ heatConst/β := by
  have ha := a.positive
  have hb := a.pos
  have hp := heat_const_nonneg
  have he (x : UnitTorus) : ‖a.G z (markedSource a x)‖ ≤ (heatConst/β)/a.S := by
    have hc : ‖markedSource a x‖ ≤ heatConst/a.S^2 := by
      have hh := heat_particle_bound a hu x
      rw [heatParticle,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
      exact (le_div_iff₀' (by positivity)).mpr hh
    refine ((a.G z).le_opNorm _).trans ((mul_le_mul (a.solve z).choose_spec.2 hc
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
    ring
  rw [markedColumn,norm_smul,Complex.norm_real,Real.norm_of_nonneg a.base_pos.le]
  exact (mul_le_mul (marked_base a) (he x) (norm_nonneg _) ha.le).trans_eq (by field_simp;ring)

/-- A tape comparison local to the selected level, without tests of future
coordinates or a lower bound on the ball radius. -/
def sharedTape (j : ℕ) (z z' : ℕ → Ω) (x : UnitTorus) (R : ℝ) :=
  matchOn j (m.restoredTape W φ h.data.i s.grid j z)
    (m.restoredTape W φ h.data.i s.grid j z') x R

theorem marked_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {t : ℝ} (y : MarkSite s t), Alarm.Thermal.Slender t →
      ∀ {x x' : UnitTorus} {M : ℝ}, 0 ≤ M → dist x' x ≤ M*Real.exp t/8 →
      ∀ {z z' : ℕ → Ω}, h.sharedTape y.k z z' x (M*Real.exp t) →
      let a := h.contact y.bound y.arc
      Real.exp (γ*M)^4 * ‖markedColumn a z x' - markedColumn a z' x'‖ ≤ C := by
  obtain ⟨D,C,γ,hD,hC,hγ,hv⟩ := matched_marked_columns W φ m B hp
  let L := 2*(heatConst/β)
  have hl : 0 ≤ L := by have := heat_const_nonneg;have := q.beta;unfold L;positivity
  refine ⟨max C (Real.exp (γ*D)*L),γ/8,hC.trans_le (le_max_left _ _),by positivity,?_⟩
  filter_upwards [hv] with A hv s w h t y hs x x' M hm hx z z' hh a
  have hr := Real.exp_pos t
  rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(γ/8*M) = γ*(M/2) by norm_num;ring]
  by_cases hd : D ≤ M/2
  · have hj : y.k < s.grid.k := by
      by_contra! hle
      have hh := y.before
      have he := s.grid.logPoint_mono hle
      rw [show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at he
      exact (not_le_of_gt hh) he
    have hu : h.sharedTape y.k z z' x' (M/2*Real.exp t) :=
      matchOn.shrink hh (by linarith only [hx,mul_nonneg hm hr.le])
    have hn := hv h hj y.arc hs (mul_le_mul_of_nonneg_right hd hr.le) hu
    rw [mul_div_cancel_right₀ _ hr.ne'] at hn
    refine (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (le_trans ?_ (le_max_left _ _))
    rw [Real.exp_neg]
    exact le_of_eq (by field_simp)
  have hu : a.S ≤ 1 := (h.true_arc_time y.bound y.arc).le.trans (pow_le_one₀ hr.le hs.1)
  have he := norm_sub_le (markedColumn a z x') (markedColumn a z' x')
  exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hd) hγ.le))
    (he.trans ((add_le_add (marked_bound a z hu x') (marked_bound a z' hu x')).trans_eq
      (two_mul _).symm)) (norm_nonneg _) (Real.exp_pos _).le).trans (le_max_right _ _)

theorem seed_price {θ χ κ : ℝ} (hθ : 0 < θ) (hu : θ ≤ χ) (hk : 0 < κ) (C : ℝ) :
    ∀ᶠ A in atTop, 8*twinUnit hk C ((gradientSize A θ)^4) ≤ A^χ := by
  let L := C^2 + 2^8*((1:ℝ)+1) + baseVolume hk + 1
  have hb : 0 ≤ baseVolume hk := decayVolume_nn _
  have hl : 0 ≤ L := by unfold L; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < θ/2 by positivity)).eventually
      (eventually_ge_atTop (8*Real.sqrt L))] with A ha h
  let Z := gradientSize A θ
  have hZ : 1 ≤ Z := Real.one_le_rpow ha (by positivity : 0 ≤ θ/8/512)
  have he : twinUnit hk C (Z^4) ≤ Real.sqrt L*Z^2 := by
    rw [twinUnit,← Real.sqrt_sq (sq_nonneg Z),← Real.sqrt_mul hl]
    refine Real.sqrt_le_sqrt ?_
    unfold L
    have hz : 1 ≤ Z^4 := one_le_pow₀ hZ
    linarith only [hz,mul_le_mul_of_nonneg_left hz (sq_nonneg C),mul_le_mul_of_nonneg_left hz hb]
  have ha₀ := zero_lt_one.trans_le ha
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg Z)).trans ?_
  unfold Z gradientSize localCap
  rw [← Real.rpow_mul_natCast ha₀.le,← Real.rpow_add ha₀]
  apply Real.rpow_le_rpow_of_exponent_le ha
  norm_num
  linarith only [hθ,hu]

end Room
end Gauge
end Critical.Shield.Method.Vary

