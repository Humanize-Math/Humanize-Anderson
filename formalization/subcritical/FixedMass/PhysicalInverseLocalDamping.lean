import FixedMass.PhysicalInverseLocalGeometry

/-! The cutoff obtained by mollifying the local source cube, as used
for the Gaussian-coordinate continuation in v9, §10.2. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance : (volume : Measure UnitTorus).IsNegInvariant where
  neg_eq_self := by
    rw [volume_pi]
    exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1 : ℝ))))
      (fun _ : Fin 4 => (volume : Measure (AddCircle (1 : ℝ))))
      (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle (1 : ℝ))))).map_eq

/-- Mollification of the indicator of the cube specifying the Gaussian
direction. -/
def unitTorusMollifiedIndicator (κ : C(UnitTorus, ℝ)) (B : Set UnitTorus) (hB : MeasurableSet B) :
    C(UnitTorus, ℝ) :=
  ⟨fun x => ∫ y, B.indicator (fun y => κ (x - y)) y, by
    apply continuous_of_dominated (bound := fun _ => ‖κ‖)
    · intro x
      exact ((κ.continuous.comp (continuous_const.sub continuous_id)).measurable.indicator hB).aestronglyMeasurable
    · intro x
      filter_upwards with y
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        exact κ.norm_coe_le_norm _
      · simp [Set.indicator_of_not_mem hy]
    · exact integrable_const _
    · filter_upwards with y
      by_cases hy : y ∈ B
      · simp only [Set.indicator_of_mem hy]
        exact κ.continuous.comp (continuous_id.sub continuous_const)
      · simp only [Set.indicator_of_not_mem hy]
        exact continuous_const⟩

theorem unitTorusMollifiedIndicator_nonneg_le_one (κ : C(UnitTorus, ℝ))
    (hκ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1) (B : Set UnitTorus) (hB : MeasurableSet B) (x : UnitTorus) :
    0 ≤ unitTorusMollifiedIndicator κ B hB x ∧ unitTorusMollifiedIndicator κ B hB x ≤ 1 := by
  change 0 ≤ (∫ y, B.indicator (fun y => κ (x - y)) y) ∧ (∫ y, B.indicator (fun y => κ (x - y)) y) ≤ 1
  have hInt : Integrable (fun y => κ (x - y)) (volume : Measure UnitTorus) :=
    (integrable_const ‖κ‖).mono' (κ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (.of_forall fun y => κ.norm_coe_le_norm (x - y))
  constructor
  · apply integral_nonneg
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      exact hκ _
    · simp only [Set.indicator_of_not_mem hy, Pi.zero_apply, le_rfl]
  · have hLe (y : UnitTorus) : B.indicator (fun y => κ (x - y)) y ≤ κ (x - y) := by
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_not_mem hy]
        exact hκ _
    have h := integral_mono (hInt.indicator hB) hInt hLe
    simpa only [integral_sub_left_eq_self _ volume x, hMass] using h

theorem unitTorusMollifiedIndicator_one (κ : C(UnitTorus, ℝ)) (hMass : (∫ x, κ x) = 1)
    (B : Set UnitTorus) (hB : MeasurableSet B) (x : UnitTorus)
    (hSupport : ∀ y, κ (x - y) ≠ 0 → y ∈ B) :
    unitTorusMollifiedIndicator κ B hB x = 1 := by
  change (∫ y, B.indicator (fun y => κ (x - y)) y) = 1
  calc
    _ = ∫ y, κ (x - y) := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_not_mem hy]
        exact (Classical.byContradiction fun h => hy (hSupport y h)).symm
    _ = _ := by rw [integral_sub_left_eq_self _ volume x, hMass]

theorem unitTorusMollifiedIndicator_zero (κ : C(UnitTorus, ℝ))
    (B : Set UnitTorus) (hB : MeasurableSet B) (x : UnitTorus)
    (hSupport : ∀ y ∈ B, κ (x - y) = 0) :
    unitTorusMollifiedIndicator κ B hB x = 0 := by
  change (∫ y, B.indicator (fun y => κ (x - y)) y) = 0
  have h : B.indicator (fun y => κ (x - y)) = 0 := by
    funext y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, hSupport y hy, Pi.zero_apply]
    · rw [Set.indicator_of_not_mem hy, Pi.zero_apply]
  simp only [h, Pi.zero_apply, integral_zero]

/-- For a normalized continuous mollifier the exact same deterministic
phase theorem applies to its mollified indicator, with kernel support
conditions encoding the two strict cube enlargements. -/
theorem exists_localTransferGeometry_mollifiedIndicator_uniform {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (z₀ : UnitTorus) {r : ℝ}, 0 < r → ∀ (E B : Set UnitTorus) (_hE : MeasurableSet E) (hB : MeasurableSet B)
        (κ : C(UnitTorus, ℝ)), (∀ x, 0 ≤ κ x) → (∫ x, κ x) = 1 →
        (∀ x ∉ E, ∀ y ∈ B, κ (x - y) = 0) →
        (∀ x ∈ unitGaugeCube z₀ r (7 * a), ∀ y, κ (x - y) ≠ 0 → y ∈ B) →
        ∃ G : LocalTransferGeometry r K, G.region = E ∧ G.d = unitTorusMollifiedIndicator κ B hB ∧
          ∀ x ∈ unitGaugeCube z₀ r a, G.χ x = 0 ∧ G.θ x = 0 := by
  obtain ⟨K,hK,hExists⟩ := exists_localTransferGeometry_unitGaugeCube_uniform ha
  refine ⟨K,hK,?_⟩
  intro z₀ r hr E B hE hB κ hκ hMass hOff hOne
  exact hExists z₀ hr E hE (unitTorusMollifiedIndicator κ B hB)
    (fun x => (unitTorusMollifiedIndicator_nonneg_le_one κ hκ hMass B hB x).2)
    (fun x hx => unitTorusMollifiedIndicator_zero κ B hB x (hOff x hx))
    (fun x hx => unitTorusMollifiedIndicator_one κ hMass B hB x (hOne x hx))

theorem exists_localTransferGeometry_mollifiedIndicator (z₀ : UnitTorus) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {r : ℝ}, 0 < r → ∀ (E B : Set UnitTorus) (_hE : MeasurableSet E) (hB : MeasurableSet B)
        (κ : C(UnitTorus, ℝ)), (∀ x, 0 ≤ κ x) → (∫ x, κ x) = 1 →
        (∀ x ∉ E, ∀ y ∈ B, κ (x - y) = 0) →
        (∀ x ∈ unitGaugeCube z₀ r (7 * a), ∀ y, κ (x - y) ≠ 0 → y ∈ B) →
        ∃ G : LocalTransferGeometry r K, G.region = E ∧ G.d = unitTorusMollifiedIndicator κ B hB ∧
          ∀ x ∈ unitGaugeCube z₀ r a, G.χ x = 0 ∧ G.θ x = 0 := by
  obtain ⟨K,hK,h⟩ := exists_localTransferGeometry_mollifiedIndicator_uniform ha
  exact ⟨K,hK,@h z₀⟩

/-- The shifted local form lower bound at radius r. -/
def physicalScaleCoercivity (m L r : ℝ) (V : UnitTorusOperator) : Prop :=
  ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤ r ^ 2 *
    (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V + ((L / r ^ 2 : ℝ) : ℂ) • 1) u⟫_ℂ).re

/-- Local comparison for bounded measurable potentials agreeing off the
perturbation cube, with the damping produced by the mollified indicator.
The constant is uniform in the potentials, the source, the imaginary
absorption, and the radius. -/
theorem exists_physical_mollifiedLocalPhase_bound (m : ℝ) (hm : 0 < m)
    (z₀ : UnitTorus) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ (E B : Set UnitTorus) (hE : MeasurableSet E) (hB : MeasurableSet B)
        (κ : C(UnitTorus, ℝ)), (∀ x, 0 ≤ κ x) → (∫ x, κ x) = 1 →
        (∀ x ∉ E, ∀ y ∈ B, κ (x - y) = 0) →
        (∀ x ∈ unitGaugeCube z₀ r (7 * a), ∀ y, κ (x - y) ≠ 0 → y ∈ B) →
      ∀ (v v' : UnitTorus → ℂ) {M M' : ℝ}
        (hv : AEStronglyMeasurable v (volume : Measure UnitTorus))
        (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖v x‖ ≤ M)
        (hv' : AEStronglyMeasurable v' (volume : Measure UnitTorus))
        (hBound' : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖v' x‖ ≤ M'),
        (∀ᵐ x ∂(volume : Measure UnitTorus), conj (v x) = v x) →
        (∀ᵐ x ∂(volume : Measure UnitTorus), conj (v' x) = v' x) →
        (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ unitGaugeCube z₀ r a → v' x = v x) →
        physicalScaleCoercivity m L r (boundedTorusMultiplication hv hBound) →
        physicalScaleCoercivity m L r (boundedTorusMultiplication hv' hBound') →
      ∀ {σ y g : ℝ}, 0 < σ → 0 < y → 0 < g → y * g ≤ 1 →
      ∀ {J : Type} (s : Finset J) (f : J → UnitTorusL2),
        (∀ j ∈ s, unitTorusL2Conjugation (f j) = f j) →
        let D := dampingSquareRoot (unitTorusMollifiedIndicator κ B hB)
        let V := boundedTorusMultiplication hv hBound
        let V' := boundedTorusMultiplication hv' hBound'
        let Ry := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ (y * g / r ^ 2) D)
        let Ry' := boundedPerturbedDomainInverse m hm (V' - Complex.I • localDamping σ (y * g / r ^ 2) D)
        let R₀ := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ 0 D)
        ‖Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, ⟪f j,Ry' (f j)⟫_ℂ) * Complex.I) -
          Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, ⟪f j,Ry (f j)⟫_ℂ) * Complex.I)‖ ≤
          C * (r ^ 2)⁻¹ / (g ^ 2 * y) * ∑ j ∈ s, localResolventEnergy E hE r R₀ (f j) := by
  obtain ⟨K,hK,hExists⟩ := exists_localTransferGeometry_mollifiedIndicator z₀ ha
  refine ⟨localTransferConstant L K, by unfold localTransferConstant; positivity,?_⟩
  intro r hr hr₁ E B hE hB κ hκ hMass hOff hOne v v' M M' hv hBound hv' hBound'
    hReal hReal' hAgree hPos hPos' σ y g hσ hy hg ha₁ J s f hf
  obtain ⟨G,hGregion,hGd,hGzero⟩ := hExists hr E B hE hB κ hκ hMass hOff hOne
  let V := boundedTorusMultiplication hv hBound
  let V' := boundedTorusMultiplication hv' hBound'
  have hAgreeχ := boundedTorusMultiplications_agree_on_cutoff hv hBound hv' hBound' hAgree G.χ
    (fun x hx => (hGzero x hx).1)
  have hAgreeθ := boundedTorusMultiplications_agree_on_cutoff hv hBound hv' hBound' hAgree G.θ
    (fun x hx => (hGzero x hx).2)
  have h := norm_physical_localDamped_phase_sub_le m hm V V'
    (boundedTorusMultiplication_inner_symmetric hv hBound hReal)
    (boundedTorusMultiplication_inner_symmetric hv' hBound' hReal')
    (boundedTorusMultiplication_commutes_continuous hv hBound)
    (boundedTorusMultiplication_commutes_continuous hv' hBound')
    (boundedTorusMultiplication_conjugation_commutes hv' hBound' hReal')
    hr hr₁ hL hK hσ hy hg ha₁ G hAgreeχ hAgreeθ hPos hPos' s f hf
  simpa only [hGregion, hGd] using h

end FixedMass
