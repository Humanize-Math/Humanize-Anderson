import Critical.ShortCubicRemainder
import Critical.PairSourceNumbers
import FixedMass.PhysicalThirdGeneratorRemainderProfile

/-! Scale-normalized bounds after subtracting the six diagonal
contractions from the physical third derivative. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance (priority := 2000) hierarchyDecEq : DecidableEq (Fin 3) := Classical.decEq _
set_option maxHeartbeats 550000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ}

def fourOrder : Order 4 := Fintype.equivOfCardEq (by simp)

def defect (μ : Measure Ω) (V : Ω → UnitTorusOperator) (x : ℝ) :=
  observe (n := 2) x (curve μ V coarseCovarianceOrder x)

def residual (μ : Measure Ω) (V : Ω → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ) :=
  physicalThirdGeneratorRemainder μ (peeling x) V (joiner a x)

def core (K : UnitTorus → ℂ) (t : ℝ) (b : ℂ) (p : Ends (Fin 3)) :=
  ∑ q : Fin 3, ∑ S : WilsonEndpointSplit q, physicalThirdDiagonalTerm t K b q S p

def coefficient (μ : Measure Ω) (V : Ω → UnitTorusOperator) (x : ℝ) :=
  physicalArityFullMass μ (peeling x) V 2

theorem cube_split (hi : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (p : Ends (Fin 3)) :
    generator μ V D x p = core (joiner a x) (radiusTime x/16) (coefficient μ V x) p +
      residual μ V a x p := by
  obtain ⟨B,hB⟩ := hi.field.bound
  have he := generator_split (I := Fin 3) μ (peeling x) (abs_nonneg B) V (connector a x)
    (joiner a x) (joiner_cont _ _) (peeled_at hi hr hd) hi.measurable
      (fun z => (hB z).trans (le_abs_self B))
  have hs (i : Fin 3) : (hierarchyRemaining i).powerset.attach =
      (Finset.univ : Finset (WilsonEndpointSplit i)) := by ext; simp
  unfold generator core residual physicalThirdGeneratorRemainder coefficient
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [vary_eq hi,he,hs,Finset.sum_sub_distrib]
  unfold physicalThirdBinaryTerm
  abel

theorem cube_source :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Inputs V D a x → Stationary μ V x → ∀ e : Order 3,
      rawCost (n := 3) x (residual μ V a x ∘ Segment.site e) ≤
        C*(fullCost μ V x fourOrder + fullCost μ V x physicalMeanEndpointOrder *
          fullCost μ V x tripleOrder + defect μ V x *
            (2*fullCost μ V x coarseCovarianceOrder + defect μ V x)) := by
  obtain ⟨C,hC,h⟩ := joiner_cost
  refine ⟨12*C,by positivity,?_⟩
  intro Ω _ μ _ V D a x G hG ha hx hπ hi hs e
  subst a
  obtain ⟨B,hB⟩ := hi.field.bound
  have hb (u : Ω) : ‖V u‖ ≤ |B| := (hB u).trans (le_abs_self B)
  have hc := h hG x hx hπ
  have hh := hc.third μ (peeling x) (abs_nonneg B) V hi.measurable hb (station hs)
  obtain ⟨hR,hRS⟩ := physicalThirdGeneratorRemainder_regular μ (peeling x)
    (abs_nonneg B) V hi.measurable hb (joiner _ _) hc.continuous (station hs)
  let R := residual μ V (matrixHeat G hG) x
  have hI : Integrable (fun z => uvScaledExteriorWeight (Real.exp x) 8 z *
      ‖R (Segment.site e z)‖) :=
    ((uvScaledExteriorWeight_continuous (Real.exp x) 8 1).mul
      (hR.comp (Segment.site_cont e)).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hp {n : ℕ} (e : Order n) : 0 ≤ fullCost μ V x e :=
    raw_nonneg (n := n) x (curve μ V e x)
  rw [stationaryOrdinaryProfile_anchoredNorm_eq (Real.exp_pos _) 3 e _ hR.measurable hRS hI,
    profile_eq hs (input_limited hi 4) fourOrder,
    profile_eq hs (input_limited hi 3) tripleOrder,
    profile_eq hs (input_limited hi 2) coarseCovarianceOrder,
    profile_eq hs (input_limited hi 1) physicalMeanEndpointOrder] at hh
  have h₁ := hp physicalMeanEndpointOrder
  have h₂ := hp coarseCovarianceOrder
  have h₃ := hp tripleOrder
  have h₄ := hp fourOrder
  have h₀ : 0 ≤ defect μ V x := observe_nonneg (n := 2) _ _
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 12*C),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add h₄ (by positivity),ENNReal.ofReal_mul h₁,
    ENNReal.ofReal_mul h₀,ENNReal.ofReal_add (by positivity) h₀,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact hh

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
