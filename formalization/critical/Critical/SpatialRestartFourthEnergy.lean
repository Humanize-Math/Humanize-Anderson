import Critical.SpatialRestartFourthBank

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

variable {P : ℕ → Heat} {F : ℕ → Field} {B : ℝ}

theorem Stack.one (h : Stack P F) (hε : 0 ≤ ε) (hi : 1-(P i).rate^4 ≤ ε) :
    ε*(mass (F (i+1)) - mass (F i)) ≤
      3*ε^2*mass (F (i+1)) + 8*osc (P i).law (F (i+1)) := by
  have he := (P i).upper (F (i+1)) hε
  rw [h.read i] at he
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (mass_nn _)) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left hi hε]

theorem Stack.whole (h : Stack P F) (hε : 0 ≤ ε) (hr : ∀ i < n, 1-(P i).rate^4 ≤ ε) :
    ε*(mass (F n)-mass (F 0)) ≤
      3*ε^2*(∑ i ∈ Finset.range n, mass (F (i+1))) +
      8*(16*mass (F 1)+4000000*∑ i ∈ Finset.range n, mass (diff F i)) := by
  have he := Finset.sum_le_sum (s:=Finset.range n)
    (fun i hi => h.one hε (hr i (Finset.mem_range.mp hi)))
  rw [← Finset.mul_sum,Finset.sum_range_sub (fun i => mass (F i)),
    Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.osc_sum n) (by norm_num)))

theorem Stack.increment (h : Stack P F) (hε : 0 < ε) (he : ε ≤ 1) (hb : 0 ≤ B)
    (ht : mass (F 1) ≤ B) (hr : ∀ i < n, 1-(P i).rate^4 ≤ ε)
    (hd : (∑ i ∈ Finset.range n, mass (diff F i)) ≤
      B + ε^2*(∑ i ∈ Finset.range n, mass (F (i+1)))) :
    mass (F n) ≤ 33000000*B/ε + (33000000*ε)*∑ i ∈ Finset.range n, mass (F (i+1)) := by
  have hc := (P 0).contract (F 1)
  rw [h.read 0] at hc
  have hi := mul_le_mul he (hc.trans ht) (mass_nn _) zero_le_one
  have hz : 0 ≤ ε^2 * ∑ i ∈ Finset.range n, mass (F (i+1)) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => mass_nn _)
  apply le_of_mul_le_mul_left _ hε
  rw [mul_add,mul_div_cancel₀ _ hε.ne']
  linarith only [h.whole hε.le hr,hi,hb,ht,hz,hd]

end Critical.Shield.Spatial.Quartic
