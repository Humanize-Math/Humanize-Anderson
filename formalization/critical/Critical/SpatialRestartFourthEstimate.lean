import Critical.SpatialRestartFourthReceipt

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticEstimateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


variable {K δ : ℝ}

theorem gronwall (hG : matrixCube G (1/8)) (v : UV)
    (hε : 0 < ε) (he : 33000000*ε ≤ 1/2) (hr : 3*(Real.exp t)^2 ≤ ε)
    (hD : 0 ≤ D) (hs : D*(δ^4+K) ≤ ε^2)
    (ht : mass (reads hG v t 1) ≤ D*Real.exp t^4)
    (hc : ∀ i < n, mass (diff (reads hG v t) i) ≤
      D*basis (Real.exp t) δ K (mass (reads hG v t (i+1)))) :
    mass (reads hG v t n) ≤
      (33000000*(1+n)*D/ε*Real.exp (66000000*ε*n))*Real.exp t^4 := by
  let R := (1+n:ℝ)*(D*Real.exp t^4)
  have hR : 0 ≤ R := by unfold R; positivity
  have ha : mass (reads hG v t 1) ≤ R :=
    ht.trans (le_mul_of_one_le_left (by positivity) (by simp))
  refine (read_balance (n:=n) hG v hε he hr hR ha ?_).trans_eq (by unfold R; ring)
  intro j hj
  have hb (i : ℕ) (hi : i ∈ Finset.range j) :
      mass (diff (reads hG v t) i) ≤ D*Real.exp t^4 + ε^2*mass (reads hG v t (i+1)) := by
    refine (hc i ((Finset.mem_range.mp hi).trans_le hj)).trans ?_
    rw [basis,mul_add,←mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (mass_nn _))
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans
    (le_add_of_nonneg_left zero_le_one)) (by positivity)) le_rfl

end Critical.Shield.Spatial.Quartic
