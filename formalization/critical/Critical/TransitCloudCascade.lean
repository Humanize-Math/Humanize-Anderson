import Critical.TransitCloudScaled

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudCascadeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- Only indices that can actually trigger near the prescribed center
are needed in the recursion. The multiplier is raised to their count,
which is independent of the total mesh length. -/
theorem cascade {X : Type*} [PseudoMetricSpace X] {I : Finset ℕ}
    (F : ℕ → X → ℝ) (x : X) {n : ℕ} (hn : I.card ≤ n)
    {R S M L : ℝ} (hs : 0 ≤ S) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hR : ((n:ℝ)+1)*S ≤ R)
    (step : ∀ l ∈ Insert.insert j I, ∀ y, dist y x + S ≤ R →
      ∀ U : ℝ, 0 ≤ U →
      (∀ k ∈ I, k < l → ∀ u, dist u y ≤ S → F k u ≤ U) →
      F l y ≤ M + L*U) :
    F j x ≤ (1+L)^n * M := by
  let before (l : ℕ) := I.filter fun k => k < l
  have h₀ : 1 ≤ 1+L := by linarith
  have h₁ : ∀ a : ℕ, ∀ l ∈ Insert.insert j I, (before l).card ≤ a →
      ∀ y, dist y x + ((a:ℝ)+1)*S ≤ R → F l y ≤ (1+L)^a*M := by
    intro a
    induction a with
    | zero =>
      intro l hI ha y hy
      rw [pow_zero,one_mul]
      have h := step l hI y (by simpa using hy) 0 le_rfl (by
        intro k hk hk'
        have hu : k ∈ before l := Finset.mem_filter.mpr ⟨hk,hk'⟩
        have := Finset.card_pos.mpr ⟨k,hu⟩
        omega)
      simpa using h
    | succ a ih =>
      intro l hI ha y hy
      push_cast at hy
      have ha' := mul_nonneg (show (0:ℝ) ≤ a+1 by positivity) hs
      have hU : 0 ≤ (1+L)^a*M := by positivity
      have h := step l hI y (by linarith only [hy,ha']) _ hU (by
        intro k hk hk' u hu
        have hsub : before k ⊂ before l := by
          refine ⟨fun i hi => ?_,fun hle => ?_⟩
          · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨h₁,h₂.trans hk'⟩
          · have hh := hle (show k ∈ before l from Finset.mem_filter.mpr ⟨hk,hk'⟩)
            exact lt_irrefl _ (Finset.mem_filter.mp hh).2
        have hcard := Finset.card_lt_card hsub
        exact ih k (Finset.mem_insert_of_mem hk) (by omega) u
          (by linarith only [hy,dist_triangle u y x,hu]))
      have hm' := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := a) h₀) hm
      rw [pow_succ]
      linarith only [h,hm']
  exact h₁ n j (Finset.mem_insert_self _ _)
    ((Finset.card_filter_le _ _).trans hn) x (by simpa using hR)

end Gauge
end Critical.Shield.Method.Vary
