import FixedMass.PhysicalCovarianceGeneratorMass
import FixedMass.PhysicalConnectorMassBound
import FixedMass.PhysicalMarkedTreeMass
import PAM4D.TaggedThirdRawDuhamelBounded

/-! The covariance generator has the manuscript's quadratic principal
coefficient, with error controlled by its actual third-profile defects. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalThirdTreeProfile_continuous {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    Continuous (physicalThirdTreeProfile α r) := by
  unfold physicalThirdTreeProfile
  apply continuous_finset_sum
  intro q hq
  unfold taggedSmoothedFreeThirdPair4
  letI (flip : Bool) : IsFiniteMeasure (taggedFreeThirdRaw4 (L := 1) (r^2) q flip) :=
    taggedFreeThirdRaw4_isFiniteMeasure (r^2) q flip
  exact (compactRelativeMeasureSmoothing4_continuous_constant (mul_pos hα (sq_pos_of_pos hr)) _).add
    (compactRelativeMeasureSmoothing4_continuous_constant (mul_pos hα (sq_pos_of_pos hr)) _)

set_option maxHeartbeats 1600000 in
theorem exists_physicalCovarianceMassDefect_le {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {m r₀ M : ℝ} (hm : 0 ≤ m) (hr₀ : 0 < r₀) (hM : 0 ≤ M) (s : ℝ)
      (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M),
      let r := Real.exp s*r₀
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let H := cutoffHeatLog m hr₀ s
      let b := physicalArityFullMass P ht V 2
      let a := (r^2 : ℝ) * physicalArityFullMass P ht V 1
      let F (i : Fin 2) := physicalRelativeCumulant P ht (fun _ ↦ V) (physicalThirdUpwardOrder i)
      let E (i : Fin 2) (z : Fin 5 → UnitTorus) := F i z - b^2 * physicalThirdTreeProfile α r z
      r ≤ 1 →
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      ‖(∫ x, ∑ i : Fin 2, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x) -
        (Real.exp (-(m*r^2)) : ℂ) * ((8*taggedHeatI 1 (r^2)+4*taggedHeatJ 1 (r^2) : ℝ)*b^2+8*a*b)‖ ≤
        C * ∑ i : Fin 2, ordinaryCumulantNorm 3 r (E i) := by
  obtain ⟨C,hC,hConn⟩ := exists_physicalConnectorMass_bound hα.le hα₁
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r₀ M hm hr₀ hM s V hV hB r ht H b a F E hr₁ hS
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  have hα' : α < 1 / 2 := by linarith
  have hMass := physicalCovarianceGenerator_mass_eq (m := m) P hr₀ hα hα' hM s V hV hB hS
  let G := physicalThirdTreeProfile α r
  let K (z : Fin 5 → UnitTorus) := physicalResidualConnector m α (r^2) (z 0-z 1)
  have hG : Continuous G := physicalThirdTreeProfile_continuous hα hr
  have hK : Continuous K := (continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (sq_pos_of_pos hr))))).comp
      ((continuous_apply 0).sub (continuous_apply 1))
  have hF (i : Fin 2) : Continuous (F i) := by
    have hR : Continuous (fun z : Fin 5 → UnitTorus ↦
        Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ physicalThirdUpwardOrder i) := by
      apply continuous_pi
      intro j
      change Continuous (fun z : Fin 5 → UnitTorus ↦
        Fin.cons (α := fun _ ↦ UnitTorus) 0 z (physicalThirdUpwardOrder i j))
      cases h : physicalThirdUpwardOrder i j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact continuous_const
      | succ k => simp only [Fin.cons_succ]; exact continuous_apply k
    exact (continuous_physicalHeatCumulant_of_operator_bound P ht hM _
      (fun _ ↦ hV) (fun _ ↦ hB)).comp hR
  have hE (i : Fin 2) : Continuous (E i) := (hF i).sub (continuous_const.mul hG)
  have hInt (F' : (Fin 5 → UnitTorus) → ℂ) (hF' : Continuous F') :
      Integrable (fun z ↦ K z*F' z) :=
    (hK.mul hF').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEach (i : Fin 2) : physicalThirdUpwardMass m α r (E i) =
      physicalThirdUpwardMass m α r (F i) - b^2*physicalThirdUpwardMass m α r G := by
    change (∫ z, K z * (F i z-b^2*G z)) = (∫ z,K z*F i z)-b^2*(∫ z,K z*G z)
    simp_rw [mul_sub,mul_left_comm (K _) (b^2)]
    rw [integral_sub (hInt _ (hF i)) ((hInt G hG).const_mul (b^2)),integral_const_mul]
  have hTree : physicalThirdUpwardMass m α r G =
      (Real.exp (-(m*r^2))*(4*taggedHeatI 1 (r^2)+2*taggedHeatJ 1 (r^2)) : ℝ) :=
    physicalThirdUpwardMass_tree hm hα hα' hr hr₁
  have hAlgebra :
      (∫ x, ∑ i : Fin 2, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x) -
        (Real.exp (-(m*r^2)) : ℂ) * ((8*taggedHeatI 1 (r^2)+4*taggedHeatJ 1 (r^2) : ℝ)*b^2+8*a*b) =
      ∑ i : Fin 2, physicalThirdUpwardMass m α r (E i) := by
    rw [hMass]
    change (∑ i : Fin 2, physicalThirdUpwardMass m α r (F i)) +
        4 * ((2*r^2*Real.exp (-(m*r^2)) : ℝ) : ℂ) * (physicalArityFullMass P ht V 1*b) -
        (Real.exp (-(m*r^2)) : ℂ) * ((8*taggedHeatI 1 (r^2)+4*taggedHeatJ 1 (r^2) : ℝ)*b^2+8*a*b) = _
    simp_rw [hEach,hTree,Fin.sum_univ_two]
    simp only [a,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat]
    ring
  rw [hAlgebra]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
  exact hConn hm hr hr₁ 0 1 (E i) ((hE i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end FixedMass

