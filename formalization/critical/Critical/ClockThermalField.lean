import Critical.ClockThermalMotion
import Critical.ClockDiagonalFrame
import Critical.ClockDiagonalPair
import FixedMass.PhysicalHeatModePairing

/-! The inverse heat multiplier costs only a constant on the low Fourier modes. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 135000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent

open LinearFlow.Meter

private theorem thermal_frequency {k : Grid 4} (hk : lowProbe k) : massiveFrequency 1 k ≤ 129 := by
  rcases hk with rfl | ⟨i,j,hk|hk⟩
  · have hh : massiveFrequency 1 0 = 1 := by simp [massiveFrequency,periodicFrequency,squareSum]
    rw [hh]
    norm_num
  · rw [hk]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]
  · have hi (d : Grid 4) : massiveFrequency 1 (-d) = massiveFrequency 1 d := by
      simp only [massiveFrequency,frequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
        Int.cast_neg,mul_neg,neg_mul,neg_sq]
    rw [hk,hi]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]


variable {k : Grid 4}

theorem warm_test (ht : 0 < t) (ht' : t ≤ 1) (hk : lowProbe k) (T : Operator) :
    (obs k T)^2 ≤ energy (warm_pos ht) T * ((Real.exp 8)^2)^2 := by
  let e := torusOperatorMode 1 k
  let b := Real.exp (t/16*frequency k)
  let f := (b:ℂ) • e
  have hx : torusFourierHeat _ (warm_pos ht).le f = e := by
    unfold f e b
    rw [map_smul,torusFourierHeat_apply_unit_mode,smul_smul,torusHeatSymbol,
      Complex.ofReal_exp,← Complex.exp_add]
    change Complex.exp (_ + -((t/16*frequency k:ℝ):ℂ)) • _ = _
    rw [add_neg_cancel,Complex.exp_zero,one_smul]
  have hb : ‖f‖ ≤ Real.exp 8 := by
    have he : ‖e‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
    unfold f b
    rw [norm_smul,he,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp]
    have hf : 1+frequency k ≤ 129 := thermal_frequency hk
    linarith only [mul_le_mul_of_nonneg_left hf ht.le,ht']
  have he := pairing (warm_pos ht) T f
  rw [hx,← inner_conj_symm,Complex.conj_re] at he
  have hp : 0 ≤ energy (warm_pos ht) T := integral_nonneg (fun _ => sq_nonneg _)
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (pow_le_pow_left₀ (norm_nonneg _) hb _) _) hp)

include h in
theorem thermal_symbol (ht : t₀ ≤ 1) (hk : lowProbe k) :
    |refSum t₀ (kinetic w.2.1) k| ≤ 195/t₀ := by
  have hx := (room_small h).le
  have he := Mass.pos y
  have hv : t₀ * refSymbol (kinetic w.2.1) k ≤ 194 := by
    refine (mul_le_of_le_one_left (refSymbol_pos hx k).le ht).trans ?_
    have h₁ : refSymbol (kinetic w.2.1) k ≤ 3/2*massiveFrequency 1 k :=
      (cube (0,0,kinetic w.2.1) hx).upper k
    linarith only [h₁,thermal_frequency hk]
  have hq : refShift t₀ (kinetic w.2.1) k ≤ 1/t₀ :=
    (correctionSymbol_le_inv_time he (refSymbol_pos hx k)).trans_eq (one_div _).symm
  rw [abs_of_pos (refSum_pos he hx k),refSum,le_div_iff₀ he]
  linarith only [hv,(le_div_iff₀ he).mp hq]

theorem scan_time : (c₀).S = t₀ := by
  change radiusTime (- -y) = _
  rw [neg_neg]

theorem thermal_factor (ht : t₀ ≤ 1) (hk : lowProbe k) : |p.modeFactor h k| ≤ 195^2 := by
  have hs : (c₀).base ≤ t₀ := (cutoffGreenSymbol_le_time zero_lt_one).trans_eq (p.scan_time h)
  rw [modeFactor,← mul_pow,abs_pow,abs_mul,abs_of_pos (c₀).base_pos]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (c₀).base_pos.le)
    ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
      ((le_div_iff₀ (Mass.pos y)).mp (thermal_symbol h ht hk))) _

def meanPrice (β : ℝ) := 2*(195^2/β+195)

include h in
theorem thermal_range (ht : t₀ ≤ 1) (hk : lowProbe k) (z : ℕ → Ω) :
    |p.observedMode k w z| ≤ (195^2/β+195)/t₀ := by
  let R := reaction (c₀).b t₀ (kinetic w.2.1) z
  have hu : ‖R‖ ≤ t₀/β := ((p.mode_frame h).1.solve z).2
  have hv := thermal_symbol h ht hk
  have he := Mass.pos y
  rw [p.mode_read h]
  change |(refSum t₀ (kinetic w.2.1) k)^2 * obs k R - refSum t₀ (kinetic w.2.1) k| ≤ _
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_pow]
  exact (add_le_add (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv _)
    ((obs_cost _ _).trans hu) (abs_nonneg _) (sq_nonneg _)) hv).trans_eq
    (by have hb := q.beta;field_simp;ring)

include h in
theorem center_range (ht : t₀ ≤ 1) (z : ℕ → Ω) :
    |p.centeredProbe w z| ≤ meanPrice β/t₀ := by
  have hh : |∫ z, p.observedMode 0 w z ∂ν₀| ≤ (195^2/β+195)/t₀ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun u => ?_) :
        ∀ᵐ u ∂ν₀, ‖p.observedMode 0 w u‖ ≤ (195^2/β+195)/t₀)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact p.thermal_range h ht (Or.inl rfl) u
  exact (abs_sub ..).trans ((add_le_add (p.thermal_range h ht (Or.inl rfl) z) hh).trans_eq
    (by unfold meanPrice;ring))

end Shot
end Gauge
end Critical.Shield.Method.Vary
