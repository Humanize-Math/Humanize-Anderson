import PaperAlignment.EarlierFocusedRitz
import PaperAlignment.EarlierRate
import PaperAlignment.EarlierNearRecords
import Critical.AnnulusFreeGradientTwinRaw

/-! Use the full sharpened Ritz allowance for local paired gates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierUniRateLayersInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3100000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar



open Tangent Tangent.Cylindrical Tangent.Even.Pieces
variable [StandardBorelSpace Ω]

open Shot.Thermal Board

open Channel
variable [Nonempty Ω]
theorem uni_rate_layers (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) {K u₀ : ℝ} (g : SensorSetup W φ m B K u₀) :
    ∃ D G L α : ℝ, 1 ≤ D ∧ 1 ≤ G ∧ 1 ≤ L ∧ 0 < α ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k < s.grid.k), A ≤ -w.1 →
      ∀ {x : UnitTorus} {R U r : ℝ}, 0 < r → Real.sqrt (s.grid.t k) ≤ r →
        D*r ≤ R → 3*R + m.padding φ h.data.i s.grid k ≤ U →
      ∀ᵐ p ∂twins W (testing U x),
      ∀ {n t : ℕ} (ht : t ≤ s.grid.k), k ≤ t → ∀ {γ c C ξ : ℝ}, 22 ≤ ξ →
        h.TightAt ht p.1 n K γ c C ξ → h.TightAt ht p.2 n K γ c C ξ →
        p.1 ∈ h.safe k → p.2 ∈ h.safe k →
      ∀ j, ∀ hj : j < k, ∀ y : UnitTorus, dist y x ≤ 2*R →
        h.SensorPair (hj.trans hk) p.1 p.2 y K A (Real.exp (saving γ n*A)) (Real.exp (-(focusedExponent m)*A)) G L
          (earlierRateScale α (focusedExponent m) A (R/r)) := by
  obtain ⟨D,T,γ,hD,hT,hγ,hp⟩ := close_probes W φ m B family.profiles
  obtain ⟨G,hG⟩ := pair_differential ψ_smooth 2
  obtain ⟨L,hL⟩ := family.probe_differential (K^2/(10*q.setup.δ))
  let α := γ/8
  have ha : 0 < α := by unfold α; positivity
  refine ⟨max D (2*|K| *T/α),G,L,α,hD.trans (le_max_left _ _),hG.positive,(hL 1).positive,ha,?_⟩
  filter_upwards [focused_upgrade g,hp,plane_universal (W:=W) (B:=B) φ m,eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (2*|K| *T)] with A hup hp hplane hA hK s w h k hk hw x R U r hr ht hR hu
  have hD₁ := (mul_le_mul_of_nonneg_right (le_max_left D (2*|K| *T/α)) hr.le).trans hR
  have hR₁ := (mul_nonneg (zero_le_one.trans hD) hr.le).trans hD₁
  have he := (le_div_iff₀ hr).mpr hR
  have he' : 2*|K| *T ≤ α*(R/r) :=
    (div_le_iff₀' ha).mp ((le_max_right _ _).trans he)
  filter_upwards [h.twin_region hk x hu] with p hx n t ht' hkt γ₁ c C ξ₀ hξ₀ p₁ p₂ hz hz' j hj y hy
  let ξ := focusedExponent m
  have hξ : 22 ≤ ξ := by unfold ξ focusedExponent;linarith only [historyExponent_nonneg m]
  let c₀ := earlierRateScale α ξ A (R/r)
  have hc : 1 ≤ c₀ := Real.one_le_exp_iff.mpr (le_min (by positivity)
    (mul_nonneg (by linarith only [hξ]) s.pos.le))
  have hc' : 2*|K| *T ≤ c₀ := by
    refine le_trans (le_min he' (hK.trans (le_mul_of_one_le_left s.pos.le (by linarith only [hξ] : 1 ≤ ξ-21)))) ?_
    exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  have hp₁ : c₀^8 ≤ Real.exp (γ*(R/r)) := by
    unfold c₀ earlierRateScale
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    unfold α
    linarith only [min_le_left (γ/8*(R/r)) ((ξ-21)*A)]
  have he₁ := hp h hk.le (a:=x) (b:=x) hr ht hD₁ (by rw [dist_self]; positivity)
    hp₁ hx (hj.trans hk) hj y hy
  refine earlier_rate_pair hk.le hj p₁.1 hL hG hz hz' (hup h _ (p₁.2.1.panels _ (hj.trans_le hkt)))
    (hup h _ (p₂.2.1.panels _ (hj.trans_le hkt))) he₁ hT.le hc hc' ?_
  have hcost := hplane h hw (coord 1) (coord_le _) K p₁.1
  have hs : Real.exp (-(6*A)) ≤ s.grid.t (j+1) := by
    have hu := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ (hj.trans hk))).trans hcost.delay
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ (s.grid.pos _)).mp hu
  have h₀ : 4 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,hA]
  have h₁ : c₀ ≤ Real.exp ((ξ-21)*A) := Real.exp_le_exp.mpr (min_le_right _ _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₀ h₁ (zero_le_one.trans hc) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans (le_trans ?_ hs)
  change Real.exp A * Real.exp ((ξ-21)*A) * Real.exp (-ξ*A) ≤ _
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [s.pos]

end Room
end Gauge
end Critical.Shield.Method.Vary