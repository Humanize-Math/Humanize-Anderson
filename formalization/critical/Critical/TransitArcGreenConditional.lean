import Critical.TransitHeatQuiet
import Critical.AnnulusBallRadius
import Critical.AnnulusFrozenDiscount
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenConditionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Metric
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable (h : s.Room w)

open Alarm.OffBall

/-- Only cells comparable with the terminal time are charged. Uniformity
in the disclosed ball permits a separate choice for each summand. -/
theorem conditional_quiet {κ H ρ : ℝ} (hj : j ≤ s.grid.k)
    (hc : h.RawCells j κ H) (d : ℕ) (x y : UnitTorus) {D₀ : Set (ℕ → Ω)}
    (he : MeasurableSet[(rawInfo W (closedBall y ρ)).space] D₀)
    (hr : ∀ l < j, s.grid.t j ≤ A^d*s.grid.t (l+1) →
      max s.buffer ρ ≤ κ*Real.sqrt (s.grid.t (l+1))) :
    (ν₀).real ({z | ¬ h.Quiet j d x z} ∩ D₀) ≤
      j*((2*(A^(d+2)+2)+1)^4*(Real.exp (-κ*A)*(ν₀).real D₀ + Real.exp (-H*A))) := by
  let τ := Real.exp (-κ*A)*(ν₀).real D₀ + Real.exp (-H*A)
  have hp : 0 ≤ τ := add_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    (Real.exp_pos _).le
  let M := A^(d+2)+2
  have ha₀ := s.pos
  have hM : 0 < M := by unfold M; positivity
  classical
  let r l := Real.sqrt (s.grid.t (l+1))
  let p l := s.grid.tiles l
  let I₀ (l : ℕ) := Finset.univ.filter (fun i : Fin (p l).n => x ∈ ball ((p l).center i) (M*r l))
  let U (l : ℕ) := if s.grid.t j ≤ A^d*s.grid.t (l+1) then
    ⋃ i ∈ I₀ l, (h.alarmCell l i ∩ D₀) else ∅
  refine le_trans (b := (ν₀).real (⋃ l ∈ Finset.range j, U l)) (measureReal_mono ?_) ?_
  · rintro z ⟨hz,hD⟩
    by_contra hn
    apply hz
    intro l hl ht u hu
    by_contra ht'
    apply hn
    apply Set.mem_biUnion (Finset.mem_range.mpr hl)
    unfold U
    rw [if_pos ht]
    refine (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ ((p l).label u),?_⟩) ⟨?_,hD⟩)
    · have h₀ : 0 < r l := Real.sqrt_pos.mpr (s.grid.pos _)
      have h₁ : 1 ≤ A := by linarith only [s.large]
      have h₂ : Real.sqrt (s.grid.t j) ≤ A^d*r l := by
        unfold r
        rw [← Real.sqrt_sq (pow_nonneg ha₀.le d),← Real.sqrt_mul (sq_nonneg _)]
        exact Real.sqrt_le_sqrt (ht.trans (mul_le_mul_of_nonneg_right
          (le_self_pow₀ (one_le_pow₀ h₁) (by decide)) (s.grid.pos _).le))
      have h₃ : A^2*Real.sqrt (s.grid.t j) ≤ A^(d+2)*r l := by
        rw [pow_add,mul_comm (A^d),mul_assoc]
        exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      have hn : dist u ((p l).center ((p l).label u)) ≤ r l := (p l).near u
      rw [mem_ball,dist_comm]
      rw [dist_comm u] at hn
      change dist u x ≤ A^2*Real.sqrt (s.grid.t j)+r l/10 at hu
      exact (dist_triangle _ u _).trans_lt (by unfold M; linarith only [hu,h₀,h₃,hn])
    · have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 l ((p l).label u)
      apply he.subset
      rw [active,Paint.active_iff]
      refine ⟨u,rfl,?_⟩
      rw [Rule.equation]
      exact ht'
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  change _ ≤ (j:ℝ)*((2*M+1)^4*τ)
  rw [show (j:ℝ)*((2*M+1)^4*τ) = ∑ _ ∈ Finset.range j, (2*M+1)^4*τ by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]]
  refine Finset.sum_le_sum fun l hl => ?_
  unfold U
  split
  next htc =>
    have ht := (Finset.mem_range.mp hl).trans_le hj
    have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
    have hd : ((I₀ l).card:ℝ) ≤ (2*M+1)^4 := by
      have hh := (p l).overlap (Real.sqrt_pos.mpr (s.grid.pos (l+1))) hu hM x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show (ν₀).real (h.alarmCell l i ∩ D₀) ≤ τ from ?_)).trans ?_)
    · obtain ⟨hb,hρ⟩ := max_le_iff.mp (hr l (Finset.mem_range.mp hl) htc)
      exact hc.charge (Finset.mem_range.mp hl) hb i y
        (rawInfo_mono (closedBall_subset_closedBall hρ) D₀ he)
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  rw [measureReal_empty]
  exact mul_nonneg (by positivity) hp

end Room
end Gauge
end Critical.Shield.Method.Vary
