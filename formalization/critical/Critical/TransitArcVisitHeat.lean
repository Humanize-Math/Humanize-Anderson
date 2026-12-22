import Critical.TransitArcVisitRead
import Critical.TransitFreezeLegs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance visitHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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
open TwoLoop.Physical TwoLoop.Return LinearFlow
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Shot
variable (p : s.Shot y) (h : s.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (s.grid.firstFace y)
open Lens Lens.Annular LinearFlow.Meter


theorem harmonic_add (v : Input) (U : (ℕ → Ω) → Operator) (k : Grid 4) (z : ℕ → Ω) :
    p.harmonicJet h v k z + p.harmonicFunctional h k z (U z) =
      p.harmonicResponse h v (p.shiftedJet h v U) k z := by
  let f : UnitTorusL2 := p.harmonicState h k z
  have he : p.harmonicFunctional h k z (U z) =
      (-(refSum t₀ 0 k)^2) * (⟪U z f,f⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
    rfl
  rw [he,harmonicJet,harmonicResponse,harmonicResponse,visit_time,shiftedJet,ContinuousLinearMap.add_apply,
    ← add_assoc,inner_add_left,inner_add_left,Complex.add_re,Complex.add_re]
  unfold f
  simp only [inner_add_left,Complex.add_re]
  ring

theorem harmonic_response (v : Input) (D : (ℕ → Ω) → Operator) (k : Grid 4) (z : ℕ → Ω) :
    let f := Pin.enter (c₀) z (torusOperatorMode 1 k)
    p.harmonicResponse h v D k z =
      ((refSum t₀ 0 k)^2*(c₀).base^2) * (⟪p.terminal h v D z f,f⟫_ℂ).re := by
  intro f
  have hg : (c₀).G z f = (p.harmonicState h k z : UnitTorusL2) :=
    DFunLike.congr_fun (Pin.incoming (c₀) z h.near q.short) (torusOperatorMode 1 k)
  have he : lift (c₀) z f = p.harmonicState h k z := Subtype.ext hg
  rw [harmonicResponse,visit_time,terminal,sandwich_pairing,he,hg,mul_assoc,
    mul_div_cancel₀ _ (sq_pos_of_pos (c₀).base_pos).ne',mul_neg,← neg_mul]

theorem warm_fixed {Y : Type} [MeasurableSpace Y] {β : ℝ} (a : Contact Y β) (z : Y)
    (ha : Screen.Near a.a β) (hd : β ≤ 1) (ht' : a.S ≤ 1) {k : Grid 4}
    (hk : lowProbe k) (T : Operator) :
    let u := Pin.enter a z (torusOperatorMode 1 k)
    (⟪T u,u⟫_ℂ).re^2 ≤ energy (warm_pos a.positive) T * (((1+8/β)*Real.exp 8)^2)^2 := by
  intro u
  let e := torusOperatorMode 1 k
  let t := a.S
  have ht : 0 < t := a.positive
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
    have hf : 1+frequency k ≤ 129 := visit_frequency hk
    linarith only [mul_le_mul_of_nonneg_left hf ht.le,ht']

  have he : Pin.heat a * Pin.inside a z = Pin.enter a z * Pin.heat a := by
    rw [Pin.inside,Pin.enter,mul_add,add_mul,mul_one,one_mul,← mul_assoc,← mul_assoc,(Pin.gain_pair a).1]
  have hw : torusFourierHeat _ (warm_pos ht).le (Pin.inside a z f) = u := by
    change (Pin.heat a * Pin.inside a z) f = _
    rw [he,ContinuousLinearMap.mul_apply,Pin.heat,hx]
  have hn : ‖Pin.inside a z f‖ ≤ (1+8/β)*Real.exp 8 :=
    ((Pin.inside a z).le_of_opNorm_le (Pin.cost a z ha hd).2 _).trans
      (mul_le_mul_of_nonneg_left hb (by have := a.pos; positivity))
  have hh := pairing (warm_pos ht) T (Pin.inside a z f)
  rw [hw] at hh
  have hp : 0 ≤ energy (warm_pos ht) T := integral_nonneg (fun _ => sq_nonneg _)
  exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (pow_le_pow_left₀ (norm_nonneg _) hn _) _) hp)

def harmonicPrice (β : ℝ) :=
  meanPrice (β/2) * 195^2 * ((1+8/β)*Real.exp 8)^2

theorem harmonicPrice_nonneg (hb : 0 < β) : 0 ≤ harmonicPrice β :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (mean_price (half_pos hb))) (sq_nonneg _)) (sq_nonneg _)

theorem weighted_harmonic_speed (v : Input) (U : (ℕ → Ω) → Operator) {k : Grid 4}
    (ht : t₀ ≤ 1) (hk : lowProbe k) (z : ℕ → Ω) {X : ℝ} (hx : |X| ≤ meanPrice (β/2)/t₀) :
    t₀^6 * (X*p.harmonicResponse h v (p.shiftedJet h v U) k z)^2 ≤
      p.square h v (p.shiftedJet h v U) z * (harmonicPrice β/t₀)^2 := by
  let T := p.terminal h v (p.shiftedJet h v U) z
  have hh := warm_fixed (c₀) z h.near q.short ((p.scan_time h).le.trans ht) hk T
  have hfac : |(refSum t₀ 0 k)^2 * (c₀).base^2| ≤ 195^2 := by
    have hs : (c₀).base ≤ t₀ := (cutoffGreenSymbol_le_time zero_lt_one).trans_eq (p.scan_time h)
    rw [← mul_pow,abs_pow,abs_mul,abs_of_pos (c₀).base_pos]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (c₀).base_pos.le)
      ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
        ((le_div_iff₀ (Mass.pos y)).mp (visit_symbol ht hk))) _
  have hp := mul_le_mul hx hfac (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [← abs_mul] at hp
  have hh' := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp 2) hh
    (sq_nonneg _) (sq_nonneg _)
  rw [sq_abs,← mul_pow] at hh'
  rw [p.harmonic_response,← mul_assoc,square,mul_assoc ((c₀).S^6)]
  refine mul_le_mul (pow_le_pow_left₀ (Mass.pos y).le (p.scan_time h).ge 6) (hh'.trans_eq ?_) (sq_nonneg _) (pow_nonneg (c₀).positive.le _)
  change _ = energy (warm_pos (c₀).positive) T * _
  unfold harmonicPrice
  ring


end Shot


end Gauge
end Critical.Shield.Method.Vary
