import Critical.PairSourceDegree
import FixedMass.PhysicalCumulantAnchoredNorm

/-! The two-slot hierarchy has exactly two binary terms for each
differentiated slot, plus the single third-order term. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceNumbersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceNumbersProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 450000


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


theorem slots_two (q : ℕ → ℝ≥0∞) :
    (∑ i : Fin 2, ordinaryHierarchySlotSource i q) =
      2 * (q 3 + 2 * (q 1 * q 2)) := by
  have he {I : Type} [Fintype I] (hI : Fintype.card I = 2) (i : I) : ordinaryHierarchySlotSource i q =
      q 3 + 2 * (q 1 * q 2) := by
    have hc : (hierarchyRemaining i).card = 1 := by simp [hierarchyRemaining,hI]
    unfold ordinaryHierarchySlotSource
    rw [hI]
    congr 1
    calc
      _ = ∑ _s ∈ (hierarchyRemaining i).powerset, q 1 * q 2 := by
        apply Finset.sum_congr rfl
        intro s hs
        have h := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hs)
        rcases show s.card = 0 ∨ s.card = 1 by omega with h₀|h₀
        · erw [show (hierarchyRemaining i \ s).card = 1 by omega,h₀]
        · erw [show (hierarchyRemaining i \ s).card = 0 by omega,h₀,mul_comm]
      _ = _ := by rw [Finset.sum_const,Finset.card_powerset,hc,nsmul_eq_mul]; norm_num
  simp only [he (Fintype.card_fin 2),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

def fullCost (μ : Measure Ω) (V : Ω → UnitTorusOperator) (x : ℝ) (e : Order n) :=
  rawCost (n := n) x (curve μ V e x)

def tripleOrder : Order 3 := Fintype.equivOfCardEq (by simp)

theorem profile_eq (hs : Stationary μ V x)
    (hl : Limited (fun _ : Fin n => V)) (e : Order n) :
    physicalArityProfile μ (peeling x) V (Real.exp x) 8 n =
      ENNReal.ofReal (fullCost μ V x e) := by
  have hc : Continuous (curve μ V e x) :=
    (hl.cont μ (peeling x)).comp (Segment.site_cont e)
  exact physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq μ (peeling x)
    (Real.exp_pos _) n _ e hl.meas (station hs)
    (((uvScaledExteriorWeight_continuous (Real.exp x) 8 1).mul hc.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem input_limited (h : Inputs V D a x) (n : ℕ) :
    Limited (fun _ : Fin n => V) := by
  obtain ⟨B,hB⟩ := h.field.bound
  exact ⟨fun _ => h.measurable,|B|,abs_nonneg _,fun _ z => (hB z).trans (le_abs_self _)⟩

theorem pair_source :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Inputs V D a x → Preserves V → Stationary μ V x →
      rawCost (n := 2) x (relativeSource μ V D x coarseCovarianceOrder) ≤
        C*(fullCost μ V x tripleOrder + 2*(fullCost μ V x physicalMeanEndpointOrder *
          fullCost μ V x coarseCovarianceOrder)) := by
  obtain ⟨C,hC,h⟩ := source_hierarchy
  refine ⟨C*2,by positivity,?_⟩
  intro Ω _ μ _ V D a x G hG ha hx hπ hi hr hs
  have hh := h hG ha hx hπ hi hr hs coarseCovarianceOrder
  have hp {n : ℕ} (e : Order n) : 0 ≤ fullCost μ V x e :=
    raw_nonneg (n := n) x (curve μ V e x)
  rw [slots_two,profile_eq hs (input_limited hi 3) tripleOrder,
    profile_eq hs (input_limited hi 2) coarseCovarianceOrder,
    profile_eq hs (input_limited hi 1) physicalMeanEndpointOrder] at hh
  have h₁ := hp physicalMeanEndpointOrder
  have h₂ := hp coarseCovarianceOrder
  have h₃ := hp tripleOrder
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*2),
    ENNReal.ofReal_add h₃ (by positivity),ENNReal.ofReal_mul hC,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul h₁]
  simpa only [ENNReal.ofReal_ofNat,mul_assoc] using hh

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
