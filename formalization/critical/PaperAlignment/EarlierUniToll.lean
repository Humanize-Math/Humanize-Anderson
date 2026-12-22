import PaperAlignment.EarlierUniPairMass
import PaperAlignment.EarlierBriefLocalCosts
import PaperAlignment.EarlierStripPositive

/-! The Ritz floor times the polynomial observation weight is negligible at every prescribed moment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniTollUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def uniToll (m : Method q.setup) (A : ℝ) :=
  Real.exp (- (Room.focusedExponent m - 22)*A)

theorem uni_toll_mass (m : Method q.setup) (b₀ a g : EarlierDrift) (B₀ σ : ℝ) (f : ℕ) :
    ∀ᶠ A in atTop, Real.exp (-((Room.focusedExponent m-21)*A))*uniPairMass b₀ a g B₀ A f*
      shortProbeConstant σ ≤ uniToll m A := by
  let c := shortProbeConstant σ
  let X := 3*(stripPulse b₀.hκ*b₀.L)^2 *
    (radialCost (show 0 < b₀.κ/4 from div_pos b₀.hκ (by norm_num)))^2*c
  let Y := 8*B₀*(uniWarmMass a 1 f+uniWarmMass g 1 f)*c
  have ht : Tendsto (fun A : ℝ => X*(A^(f*2*7+6)*Real.exp (-A))+
      Y*(A^(f*2*9+42)*Real.exp (-A))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (f*2*7+6)).const_mul X).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (f*2*9+42)).const_mul Y)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with A hA
  have hu : uniPairMass b₀ a g B₀ A f*c ≤ Real.exp A := by
    rw [←div_le_one (Real.exp_pos A),div_eq_mul_inv,←Real.exp_neg]
    refine le_trans (le_of_eq ?_) hA
    unfold X Y uniPairMass uniWarmMass
    simp only [one_pow]
    ring
  refine (le_trans (le_of_eq (mul_assoc _ _ _))
    (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)).trans_eq ?_
  unfold uniToll
  rw [←Real.exp_add]
  congr 1
  ring

theorem uni_toll_small (m : Method q.setup) {K₂ : ℝ} (hK : 2*K₂ ≤ historyExponent m) {A : ℝ} (ha : 0 ≤ A) :
    uniToll m A * Real.exp ((historyExponent m+41)*A) ≤ Real.exp (-(K₂+6+1)*A) := by
  unfold uniToll Room.focusedExponent
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hK ha,ha]

theorem uni_toll_costs {ρ : ℕ} (hρ : ρ ≠ 0) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ θ Z : ℝ)
    (n : ℕ) (hK : 2*K₂ ≤ historyExponent m) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      d.ThermalReserve ρ → ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (Tangent.Radii.radius N A θ 0) X (A^6*H) →
      ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ ρ Y (Real.exp (-K₂*A)*H) ∧ ∀ᵐ z ∂ν₀,
        ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        let b := d.site hi
        let T := d.current hi hi X z
        uniToll m A*(b.S*‖T‖) ≤ Y z := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop ((2*(2*n)+1:ℕ):ℝ)]
    with N hn hcount A s w d k hk hres X H hX
  have hf := hT A (hn.trans d.fit.low)
  have hc := uni_toll_small m hK s.pos.le
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  have hi (a : I) : i a < Tangent.Radii.count N A θ := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans_lt hk
  let L := uniToll m A
  have hL : 0 ≤ L := by
    have := s.pos
    unfold L uniToll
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