import Critical.SpatialRestartFourthPath

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticAcrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {U E : ℕ → UnitTorus → ℝ} {d H L : ℝ}

theorem Growth.across (h : Growth U E n d H) (hd : 0 ≤ d)
    (hu : 0 ≤ U i x) (he : ∀ l, 0 ≤ E l x)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hk : j-i ≤ k)
    (hL : Real.exp (d*k+H) ≤ L) :
    U j x ≤ L * (U i x + ∑ l ∈ Finset.Ico i j, E l x) := by
  obtain ⟨r,hr,hc,hm⟩ := h
  let c (l : ℕ) := ∑ m ∈ Finset.Ico i l, r x m
  have hnn (l : ℕ) : 0 ≤ c l := Finset.sum_nonneg fun m _ => hr _ _
  have aux : ∀ l, i ≤ l → l ≤ n →
      U l x ≤ Real.exp (d*(l-i:ℕ)+c l)*(U i x + ∑ m ∈ Finset.Ico i l, E m x) := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base => intro; simp [c]
    | succ k hk ih =>
      intro hkn
      refine (hm k hkn (hi.trans hk) x).trans ?_
      have hc' : c (k+1) = c k + r x k := Finset.sum_Ico_succ_top hk _
      rw [show k+1-i = k-i+1 by omega,Nat.cast_add,Nat.cast_one,hc', Finset.sum_Ico_succ_top hk]
      have hv : E k x ≤ Real.exp (d*((↑(k-i:ℕ):ℝ)+1)+(c k+r x k)) * E k x :=
        le_mul_of_one_le_left (he k) (Real.one_le_exp_iff.mpr (by
          have := hnn k
          have := hr x k
          positivity))
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le) hv).trans_eq ?_
      rw [←mul_assoc, ←Real.exp_add,
        show d+r x k+(d*(↑(k-i:ℕ):ℝ)+c k) =
          d*((↑(k-i:ℕ):ℝ)+1)+(c k+r x k) by ring]
      ring
  have hc' : c j ≤ H := le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (by intro m hm; exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hm).2.trans_le hj))
    (fun m _ _ => hr _ _)) (hc x)
  exact (aux j hij hj).trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr
    (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hd) hc')).trans hL)
      (add_nonneg hu (Finset.sum_nonneg fun l _ => he l)))

end Critical.Shield.Spatial.Quartic
