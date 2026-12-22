import Critical.AnnulusRateSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateBillBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

namespace Shot

local instance annularRateBillSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularRateBillBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local

open scoped ScoreNoise




variable (p : s.Shot y) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace y
local notation "E₀" => h.safe (s.grid.firstFace y)


/-- Exceptional sets for the heat estimates may depend on the insertion index.
The large amplification on failures of sparse occupancy is paid only once. -/
theorem feedback_bill (hs : (a₀).S ≤ 1) {K G F : ℝ} (hG : 0 ≤ G)
    (hk : (Room.motionBudget s:ℝ)*‖h.combined (coord ((j₀)+1)) j₀‖ ≤ K)
    {H : Set (ℕ → Ω)} (hH : MeasurableSet H)
    (ha : h.Activation j₀ R)
    (hc : ∀ z ∉ H, h.Rated z j₀ G)
    (he : ∀ l < j₀, ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*A) ∧
      ∀ z ∉ E, ∀ᵐ x ∂(volume : Measure UnitTorus),
        ‖Sync.heat (s.grid.pos (l+1)) s.rolling_good.2.1.1 ((a₀).response z) x‖ ≤ F) :
    |∫ z in E₀, p.tested h (h.feedback j₀) z ∂ν₀| ≤
      (j₀:ℝ) * (q.setup.M*G*F^2*R + q.setup.M*G*(2/β)^2*Real.exp (-8*A)) +
      ((K+|w.2.1.2.1|)*(2/β)^2) * (ν₀).real H := by
  classical
  choose! E hE hr hu using he
  let D := h.uniformRate j₀ j₀
  let M := (K+|w.2.1.2.1|)*(2/β)^2
  have hK : 0 ≤ K := by exact le_trans (by positivity) hk
  have hm : 0 ≤ M := mul_nonneg (add_nonneg hK (abs_nonneg _)) (sq_nonneg _)
  let c (l : ℕ) := h.sliceBill (E l) F G l
  let f (z : ℕ → Ω) := ∑ l ∈ Finset.range (j₀), c l z
  have hi (l) (hl : l ∈ Finset.range (j₀)) : Integrable (c l) ν₀ :=
    h.sliceBill_int (hE l (Finset.mem_range.mp hl))
  have hi₀ : Integrable f ν₀ := integrable_finset_sum _ hi
  have hi₁ : Integrable (H.indicator (fun _ => M)) ν₀ := (integrable_const _).indicator hH
  rw [← Real.norm_eq_abs,←integral_indicator (h.safe_meas p.bound)]
  refine (norm_integral_le_of_norm_le (hi₀.add hi₁) ?_).trans ?_
  · filter_upwards [p.tested_split h] with z hz
    rw [Real.norm_eq_abs]
    have hn : 0 ≤ f z := Finset.sum_nonneg fun l _ => h.sliceBill_nn hG z
    have hh : 0 ≤ H.indicator (fun _ => M) z := indicator_nonneg (fun _ _ => hm) z
    by_cases h₀ : z ∈ E₀
    · rw [indicator_of_mem h₀]
      by_cases h₁ : z ∈ H
      · rw [Pi.add_apply,indicator_of_mem h₁]
        refine le_trans ?_ (le_add_of_nonneg_left hn)
        have h₂ : p.tested h (h.feedback j₀) z = p.tested h D z +
            w.2.1.2.1*‖(a₀).response z‖^2 := by
          unfold D
          rw [hz h₀]
          ring
        rw [h₂]
        refine (abs_add_le _ _).trans ?_
        unfold M
        rw [abs_mul,abs_of_nonneg (sq_nonneg ‖(a₀).response z‖),add_mul]
        have hv := pow_le_pow_left₀ (norm_nonneg _) ((a₀).response_le hs z) 2
        exact add_le_add ((p.tested_bound h D z).trans
          (mul_le_mul ((h.uniform_bound j₀ p.bound z).trans hk) hv (sq_nonneg _) hK))
          (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
      exact le_trans (h.feedback_local (E := E) z _ hG (hc z h₁) ((a₀).response_le hs z)
        (fun l hl => hu l hl z)) (le_add_of_nonneg_right hh)
    rw [indicator_of_not_mem h₀,abs_zero]
    exact add_nonneg hn hh
  · simp only [Pi.add_apply]
    rw [integral_add hi₀ hi₁,integral_indicator hH,setIntegral_const,smul_eq_mul,
      mul_comm ((ν₀).real H)]
    refine add_le_add ?_ le_rfl
    unfold f
    rw [integral_finset_sum _ hi]
    refine le_trans (Finset.sum_le_sum (s := Finset.range (j₀)) (fun l hl =>
      h.sliceBill_price (F:=F) ha (Finset.mem_range.mp hl) hG
        (hE l (Finset.mem_range.mp hl)) (hr l (Finset.mem_range.mp hl)))) ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end Shot
end Gauge
end Critical.Shield.Method.Vary
