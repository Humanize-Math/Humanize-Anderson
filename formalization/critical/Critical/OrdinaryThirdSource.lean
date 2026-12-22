import Critical.ShortCubicHierarchy

/-! The three differentiated slots require only a sharp covariance estimate.
Small power losses are harmless on the first, third and fourth cumulants. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance (priority := 2000) thirdOrdinaryDecEq : DecidableEq (Fin 3) := Classical.decEq _
set_option maxHeartbeats 250000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ}

theorem slots_three (q : ℕ → ℝ≥0∞) :
    (∑ i : Fin 3, ordinaryHierarchySlotSource i q) ≤
      3 * (q 4 + 4*(q 1*q 3 + q 2*q 2)) := by
  let V := q 1*q 3 + q 2*q 2
  have he (i : Fin 3) : ordinaryHierarchySlotSource i q ≤ q 4 + 4*V := by
    have hc : (hierarchyRemaining i).card = 2 := by simp [hierarchyRemaining]
    unfold ordinaryHierarchySlotSource
    rw [Fintype.card_fin]
    refine add_le_add le_rfl (le_trans ?_ (show (∑ _s ∈ (hierarchyRemaining i).powerset, V) = 4*V by
      rw [Finset.sum_const,Finset.card_powerset,hc,nsmul_eq_mul]; norm_num).le)
    refine Finset.sum_le_sum ?_
    intro s hs
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hs)
    rcases show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega with h₀|h₀|h₀
    · erw [show (hierarchyRemaining i \ s).card = 2 by omega,h₀]
      exact le_add_right le_rfl
    · erw [show (hierarchyRemaining i \ s).card = 1 by omega,h₀]
      exact le_add_left le_rfl
    · erw [show (hierarchyRemaining i \ s).card = 0 by omega,h₀,mul_comm]
      exact le_add_right le_rfl
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem third_source :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Inputs V D a x → Preserves V → Stationary μ V x →
      rawCost (n := 3) x (relativeSource μ V D x tripleOrder) ≤
        C*(fullCost μ V x fourOrder + 4*(fullCost μ V x physicalMeanEndpointOrder *
          fullCost μ V x tripleOrder + (fullCost μ V x coarseCovarianceOrder)^2)) := by
  obtain ⟨C,hC,h⟩ := source_hierarchy
  refine ⟨C*3,by positivity,?_⟩
  intro Ω _ μ _ V D a x G hG ha hx hπ hi hr hs
  have hh := (h hG ha hx hπ hi hr hs tripleOrder).trans
    (mul_le_mul_of_nonneg_left (slots_three _) (zero_le _))
  have hp {n : ℕ} (e : Order n) : 0 ≤ fullCost μ V x e :=
    raw_nonneg (n := n) x (curve μ V e x)
  rw [profile_eq hs (input_limited hi 4) fourOrder,
    profile_eq hs (input_limited hi 3) tripleOrder,
    profile_eq hs (input_limited hi 2) coarseCovarianceOrder,
    profile_eq hs (input_limited hi 1) physicalMeanEndpointOrder] at hh
  have h₁ := hp physicalMeanEndpointOrder
  have h₂ := hp coarseCovarianceOrder
  have h₃ := hp tripleOrder
  have h₄ := hp fourOrder
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [sq,ENNReal.ofReal_mul (by positivity : 0 ≤ C*3),
    ENNReal.ofReal_add h₄ (by positivity),ENNReal.ofReal_mul hC,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_add (mul_nonneg h₁ h₃) (by positivity),
    ENNReal.ofReal_mul h₁,ENNReal.ofReal_mul h₂]
  simpa only [ENNReal.ofReal_ofNat,mul_assoc] using hh

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
