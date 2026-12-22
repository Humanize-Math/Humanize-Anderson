import Critical.AnnulusRateStep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRateWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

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


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)

variable (z : ℕ → Ω) (V : ℕ → Op) {g U : ℝ}


def RateProbes (s : Gauge W φ m B A) (K : ℝ) : Prop :=
  ∀ j < s.grid.k, ∀ y i, ‖(m.probes (Real.sqrt (s.grid.t (j+1)))).p i y‖ ≤ K

variable {n d k : ℕ}

theorem stationary_window (hj : j < s.grid.k) (hk : j ≤ k)
    (hz : h.Follows z 0 V 0 k) (hg : ‖V 0‖ ≤ g) (hp : RateProbes s K)
    (hs : Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A)
    (ha : ((n:ℝ)+1)*activationReach m A ≤ A^2+1)
    (hu : 0 ≤ U) (x : UnitTorus)
    (hh : ∀ l < j, A^d*s.grid.t (l+1) < τ → ∀ u, h.amplitudeNorm z V l u ≤ U) :
    h.amplitudeNorm z V j x ≤
      (1+stageGain s K)^n * (cellGain m K*g + stageGain s K*U) := by
  obtain ⟨I,hI,hL⟩ := hs j hk hj x
  let J := I ∩ Finset.range j
  let S := activationReach m A * Real.sqrt τ
  let R := (A^2+1) * Real.sqrt τ
  have h₀ : 0 ≤ S := mul_nonneg (activationReach_nonneg m s.pos.le) (Real.sqrt_nonneg _)
  have h₁ : 0 ≤ stageGain s K := stageGain_nn _ _
  have h₂ : 0 ≤ cellGain m K*g + stageGain s K*U :=
    add_nonneg (mul_nonneg (cellGain_nonneg _ _) ((norm_nonneg _).trans hg)) (mul_nonneg h₁ hu)
  have h₃ : ((n:ℝ)+1)*S ≤ R := by
    unfold S R
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
  refine cascade (I:=J) (j:=j) (h.amplitudeNorm z V) x
    ((Finset.card_le_card Finset.inter_subset_left).trans hI) h₀ h₂ h₁ h₃ ?_
  intro l hl y hy T ht hrec
  have hlj : l ≤ j := by
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact le_rfl
    exact (Finset.mem_range.mp (Finset.mem_inter.mp hl).2).le
  have hf : h.Follows z 0 V 0 l := fun i hi => hz i
    (Finset.mem_Ico.mpr ⟨Nat.zero_le _,(Finset.mem_Ico.mp hi).2.trans_le (hlj.trans hk)⟩)
  have hlj' := hlj.trans_lt hj
  rw [add_assoc,← mul_add]
  refine h.stationary_step z V hlj' hf hg (hp l hlj') (add_nonneg hu ht) y ?_
  intro i hi u hd he
  have hij := hi.trans_le hlj
  by_cases hl' : A^d*s.grid.t (i+1) < τ
  · exact (hh i hij hl' u).trans (le_add_of_nonneg_right ht)
  have hS : dist u y ≤ S := hd.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hlj) hj))
    (activationReach_nonneg m s.pos.le))
  have hR : dist u x ≤ R := (dist_triangle u y x).trans
    ((add_le_add hS le_rfl).trans ((add_comm _ _).le.trans hy))
  exact (hrec i (Finset.mem_inter.mpr ⟨hL i hij (le_of_not_gt hl') u hR he,
    Finset.mem_range.mpr hij⟩) hi u hS).trans (le_add_of_nonneg_left hu)

end Room
end Gauge
end Critical.Shield.Method.Vary
