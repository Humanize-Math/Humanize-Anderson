import Critical.SpatialRestartFourthEnergy

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticGronwallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

variable {P : ℕ → Heat} {F : ℕ → Field} {B : ℝ}

theorem Stack.balance (h : Stack P F) (hε : 0 < ε) (he : 33000000*ε ≤ 1/2)
    (hb : 0 ≤ B) (ht : mass (F 1) ≤ B) (hr : ∀ i < n, 1-(P i).rate^4 ≤ ε)
    (hd : ∀ j ≤ n, (∑ i ∈ Finset.range j, mass (diff F i)) ≤
      B + ε^2*(∑ i ∈ Finset.range j, mass (F (i+1)))) :
    mass (F n) ≤ 33000000*B/ε*Real.exp (66000000*ε*n) := by
  let c (j : ℕ) := 33000000*B/ε + (33000000*ε)*∑ i ∈ Finset.range j, mass (F (i+1))
  have hi (j) (hj : j ≤ n) : mass (F j) ≤ c j :=
    h.increment hε (by linarith only [he]) hb ht
      (fun i hi => hr i (hi.trans_le hj)) (hd j hj)
  have hc : ∀ j ≤ n, c j ≤ 33000000*B/ε*Real.exp (66000000*ε*j) := by
    intro j
    induction j with
    | zero => intro; simp [c]
    | succ j ih =>
      intro hj
      have heq : c (j+1) = c j + (33000000*ε)*mass (F (j+1)) := by
        unfold c
        rw [Finset.sum_range_succ,mul_add,add_assoc]
      have h₂ : mass (F (j+1)) ≤ 2*c j := by
        linarith only [hi _ hj,heq,mul_le_mul_of_nonneg_right he (mass_nn (F (j+1)))]
      have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 33000000*ε)
      have h₄ : c (j+1) ≤ c j*(66000000*ε+1) := by linarith only [heq,h₃]
      rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,←mul_assoc]
      exact h₄.trans (mul_le_mul (ih (by omega)) (Real.add_one_le_exp _) (by positivity) (by positivity))
  exact (hi n le_rfl).trans (hc n le_rfl)

end Critical.Shield.Spatial.Quartic
