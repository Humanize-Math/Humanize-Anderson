import PaperAlignment.EarlierBriefWarmConstruct
import PaperAlignment.EarlierStripPositive

/-! Simultaneous control of positive-kernel truncation errors for all candidate indices. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefLocalCostsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
variable {κ : ℝ}

def briefLocalTail (hκ : 0 < κ) (D A σ : ℝ) (f : ℕ) :=
  Real.exp (-(κ/6*A^3))*(D * A^f * (radialCost (show 0 < κ/2/4 by positivity))^2)*shortProbeConstant σ

theorem brief_local_tail (hκ : 0 < κ) (D σ : ℝ) (f : ℕ) (h K : ℝ) :
    ∀ᶠ A in atTop, briefLocalTail hκ D A σ f * Real.exp ((h+41)*A) ≤ Real.exp (-K*A) := by
  let U := D * (radialCost (show 0 < κ/2/4 by positivity))^2 * shortProbeConstant σ
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (6*(1+(f:ℝ)+h+41+K)/κ)] with A hc ha₁ ht
  have ha := zero_le_one.trans ha₁
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hw : U*A^f ≤ Real.exp A * Real.exp A^f :=
    mul_le_mul (hc.trans he) (pow_le_pow_left₀ ha he _) (pow_nonneg ha f) (Real.exp_pos _).le
  have hh : briefLocalTail hκ D A σ f = (U*A^f)*Real.exp (-(κ/6*A^3)) := by
    unfold U briefLocalTail
    ring
  rw [hh]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp ht) ha,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha₁ (by decide : 2 ≤ 3)) hκ.le]

theorem brief_local_costs {ρ : ℕ} (hρ : ρ ≠ 0) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ θ Z : ℝ)
    (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (D : ℝ) (hD : 0 ≤ D) (f : ℕ) (σ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      d.ThermalReserve ρ → ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (Tangent.Radii.radius N A θ 0) X (A^6*H) →
      ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ ρ Y (Real.exp (-K₂*A)*H) ∧ ∀ᵐ z ∂ν₀,
        ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        let b := d.site hi
        let T := d.current hi hi X z
        briefLocalTail hκ D A σ f*(b.S*‖T‖) ≤ Y z := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((brief_local_tail hκ D σ f (historyExponent m) (K₂+6+1)).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop ((2*(2*n)+1:ℕ):ℝ)]
    with N hn hcount A s w d k hk hres X H hX
  obtain ⟨hc,hf⟩ := hT A (hn.trans d.fit.low)
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  have hi (a : I) : i a < Tangent.Radii.count N A θ := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans_lt hk
  let L := briefLocalTail hκ D A σ f
  have hL : 0 ≤ L := by
    have := s.pos
    unfold L briefLocalTail shortProbeConstant
    positivity
  choose U hU hU' using fun a : I => d.operator_envelope hres hρ (hi a).le X hf
  have hY (a : I) : Bound ν₀ ρ (fun z => L * ‖U a z‖) (Real.exp (-(K₂+6+1)*A)) := by
    refine ((hU a).norm.scale L).mono ?_
    rw [Real.norm_of_nonneg hL]
    exact hc
  obtain ⟨Y,hY',hY''⟩ := brief_pack_order hρ (hcount.trans d.fit.low) hY
  refine ⟨_,(hY'.norm.scale (A^6*H)).mono (strip_scale s.pos hX.nn),?_⟩
  have hz₀ (a : I) : ∀ᵐ z ∂ν₀, forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0 →
      d.current (hi a).le (hi a).le X z = 0 := by
    by_cases hv : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
    · filter_upwards [d.prior_idle (hi a).le (hi a).le hv] with z h _
      exact h
    exact .of_forall fun _ h => (hv h).elim
  filter_upwards [ae_all_iff.mpr hU',ae_all_iff.mpr hz₀] with z hz hz₀' a j hj b₀ T₀
  have hσ := (Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).le
  by_cases hv : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · unfold T₀
    rw [hz₀' a hv,norm_zero,mul_zero,mul_zero]
    exact mul_nonneg hX.nn (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (hz a) hL).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ((hY'' z a).trans (le_abs_self _)) hσ).trans
    (mul_le_mul_of_nonneg_right (hX.scale hv) (abs_nonneg (Y z)))



end Board
end Gauge
end Critical.Shield.Method.Vary
end