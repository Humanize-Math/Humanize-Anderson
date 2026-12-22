import PaperAlignment.EarlierDriftPatch

/-! Weighted sharp control of the inverse on any selection of signed insertions. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierDriftSumInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i j : ℕ}
    (h : s.Room w) {z : ℕ → Ω} {x : UnitTorus} {R E F τ : ℝ} (hτ : 0 < τ)

open scoped ContinuousMap
local notation "H" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)

theorem earlier_patch_sum (Q : ℕ → Q₀) {D r : ℝ} (hD : 0 ≤ D)
    (I : Finset ℕ) (hb : ∀ l ∈ I, ∀ y, |Q l y| ≤ D)
    (hr : ∀ l ∈ I, Real.sqrt (s.grid.t (l+1)) ≤ r)
    (hv : ∀ l ∈ I, s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 < 2*τ →
      ∀ y, dist y x ≤ A^2*r+Real.sqrt (s.grid.t (l+1))/10 → Q l y = 0) :
    Board.PatchLeg hτ x r A ((∑ l ∈ I,priceAt s l)*D) (∑ l ∈ I,s.update l (Q l)) := by
  constructor
  · rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => update_norm s l _ hD (hb l hl))
  intro a ha hu v hv'
  have hl : 0 ≤ leak ⌊A⌋₊ := by unfold leak; positivity
  have hc : Confined x (a*r) (v:H) := by
    filter_upwards [hv'] with y hy
    exact fun hd => hy (fun h' => (not_le.mpr hd) h')
  have hz : Confined x (2*(a*r)) (0:H) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy
    exact fun _ => hy
  rw [ContinuousLinearMap.sum_apply]
  induction I using Finset.induction_on with
  | empty => exact ⟨0,hz,by simp,by simp⟩
  | @insert l I hI ih =>
    have H₁ := ih (fun n hn => hb n (Finset.mem_insert_of_mem hn))
      (fun n hn => hr n (Finset.mem_insert_of_mem hn))
      (fun n hn => hv n (Finset.mem_insert_of_mem hn))
    have hr' := hr l (Finset.mem_insert_self _ _)
    have h₀ : 0 ≤ r := (Real.sqrt_nonneg _).trans hr'
    have h₂ : Tight hτ x (2*(a*r)) (priceAt s l*D*‖(v:H)‖)
        (priceAt s l*D*(2*leak ⌊A⌋₊*‖(v:H)‖)) (s.update l (Q l) (v:H)) := by
      rcases le_or_gt (2*τ) (s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2) with ht|ht
      · exact earlier_cut_update l (Q l) hD (hb l (Finset.mem_insert_self _ _)) hτ ht
          (hr'.trans (le_mul_of_one_le_left h₀ ha)) hc le_rfl
      have hp : 0 ≤ priceAt s l := div_nonneg q.setup.nonneg (s.grid.pos _).le
      have hq := quiet_insert s l (Q l) hv' (fun y hy =>
        hv l (Finset.mem_insert_self _ _) ht y (hy.trans
          (add_le_add (mul_le_mul_of_nonneg_right hu h₀) le_rfl)))
      exact ⟨0,hz,by rw [norm_zero]; positivity,by rw [hq,map_zero,sub_zero,norm_zero]; positivity⟩
    rw [Finset.sum_insert hI,Finset.sum_insert hI]
    convert h₂.join H₁ using 1 <;> ring

end Room
end Gauge
end Critical.Shield.Method.Vary