import Critical.TransitPointEarlier

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointSumInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {μ : Measure Y} {E : Type} [NormedAddCommGroup E]
    {f : Y → E} {D : ℝ} {S : Finset ℕ} {u : ℕ → Y → ℝ} {c : ℕ → ℝ}

/-- Minkowski's bound with common RMS control and arbitrary deterministic
scale weights. No independence between the scales is used. -/
theorem sum_cost (hf : AEStronglyMeasurable f μ)
    (he : ∀ᵐ z ∂μ, ‖f z‖ ≤ ∑ j ∈ S, c j*u j z)
    (hp : ∀ j ∈ S, 0 ≤ c j)
    (hi : ∀ j ∈ S, Cost μ (fun z => (u j z)^2) D) :
    Cost μ (fun z => ‖f z‖^2) ((∑ j ∈ S, c j)*D) := by
  let C := ∑ j ∈ S, c j
  have hc : 0 ≤ C := Finset.sum_nonneg hp
  have h₁ (j : ℕ) (hj : j ∈ S) : Integrable (fun z => c j*(u j z)^2) μ :=
    (hi j hj).1.const_mul _
  have h₂ : Integrable (fun z => C*(∑ j ∈ S, c j*(u j z)^2)) μ :=
    (integrable_finset_sum S h₁).const_mul _
  have hh : ∀ᵐ z ∂μ, ‖f z‖^2 ≤ C*(∑ j ∈ S, c j*(u j z)^2) := by
    filter_upwards [he] with z hz
    refine (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans ?_
    have hw := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => Real.sqrt (c j))
      (fun j => Real.sqrt (c j)*u j z)
    have h₃ : (∑ j ∈ S, Real.sqrt (c j) ^ 2) = C :=
      Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hp j hj)
    have h₄ : (∑ j ∈ S, Real.sqrt (c j) * (Real.sqrt (c j)*u j z)) =
        ∑ j ∈ S, c j*u j z := by
      exact Finset.sum_congr rfl fun j hj => by rw [← mul_assoc,Real.mul_self_sqrt (hp j hj)]
    have h₅ : (∑ j ∈ S, (Real.sqrt (c j)*u j z)^2) =
        ∑ j ∈ S, c j * (u j z)^2 :=
      Finset.sum_congr rfl fun j hj => by rw [mul_pow,Real.sq_sqrt (hp j hj)]
    rw [h₄,h₃,h₅] at hw
    exact hw
  have hm : Integrable (fun z => ‖f z‖^2) μ := by
    refine h₂.mono' ?_ (hh.mono fun z hz => (Real.norm_of_nonneg (sq_nonneg _)).le.trans hz)
    exact (continuous_norm.pow 2).comp_aestronglyMeasurable hf
  refine ⟨hm,(integral_mono_ae hm h₂ hh).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum S h₁,mul_pow, sq (∑ j ∈ S, c j),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hi j hj).2 (hp j hj)

variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
open scoped ContinuousMap

theorem update_norm (s : Gauge W φ m B A) (j : ℕ)
    (Q : C(UnitTorus,ℝ)) {H : ℝ} (hh : 0 ≤ H) (hu : ∀ x, |Q x| ≤ H) :
    ‖s.update j Q‖ ≤ priceAt s j * H := by
  let t := s.grid.t (j+1)
  have ht := s.grid.pos (j+1)
  let T := Screen.CutHeat.operator
    (div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable t) (Seed.χ_range t)
  have hf : ‖T‖ ≤ 1 :=
    (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1))
      (by positivity : 0 < Real.sqrt t/20) (χ_measurable _) (χ_range _) (χ_inner ht)).contract
  have hc := multiplication_variation Q 0 hh (fun x => by simpa using hu x)
  rw [← sub_zero (s.update j Q),← map_zero (s.update j)]
  have hp := div_nonneg q.setup.nonneg ht.le
  refine (correction_variation q.setup.M t T (Screen.multiplication Q)
    (Screen.multiplication 0)).trans (mul_le_mul ?_ hc (norm_nonneg _) hp)
  rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg hp]
  exact (mul_le_of_le_one_right (mul_nonneg hp (norm_nonneg _)) hf).trans
    (mul_le_of_le_one_right hp hf)

theorem later_safe (h : s.Room w) {i j : ℕ} (hi : i ≤ j) :
    h.safe j ⊆ h.safe i := by
  intro z hz h'
  apply hz
  rcases h' with h'|h'
  · exact Or.inl h'
  obtain ⟨l,hl,hh⟩ := Set.mem_iUnion₂.mp h'
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr
    ((Finset.mem_range.mp hl).trans_le hi),hh⟩)

end Gauge.Shot
end Critical.Shield.Method.Vary
