import FixedMass.CanonicalLimit
import FixedMass.QuadraticTightnessFourier
import FixedMass.QuadraticTightnessJoint

/-! Compact containment for the actual joint law in v9, §11.1,
once the diagonal phase comparison has been established. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω]

theorem joint_fourier_compact_of_kernel_phases (p : ProbabilityMeasure Ω)
    (u : Ω → UnitTorusDistribution) (hu : Measurable u)
    (k : ℕ → Ω → UnitTorusSymmetricKernel) (hk : ∀ n, Measurable (k n))
    (kLim : Ω → UnitTorusSymmetricKernel) (hLim : Measurable kLim)
    (hChar : ∀ f : UnitTorusRapidCoefficientSpace,
      Tendsto (fun n ↦ testedCharacteristic (p : Measure Ω)
        (fun ω ↦ unitTorusKernelQuadratic (k n ω) f) 1) atTop
        (𝓝 (testedCharacteristic (p : Measure Ω)
          (fun ω ↦ unitTorusKernelQuadratic (kLim ω) f) 1))) :
    ∀ δ > (0 : ℝ≥0∞), ∃ K : Set UnitTorusJointDistribution, IsCompact K ∧
      (p.map (hu.prodMk hLim).aemeasurable : Measure _) Kᶜ ≤ δ ∧
      ∀ n, (p.map (hu.prodMk (hk n)).aemeasurable : Measure _) Kᶜ ≤ δ := by
  intro δ hδ
  have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  let k' : ℕ → Ω → UnitTorusSymmetricKernel := Nat.rec kLim (fun n _ ↦ k n)
  have hk' (n : ℕ) : Measurable (k' n) := by cases n with
    | zero => exact hLim
    | succ n => exact hk n
  have hChar' (f : UnitTorusRapidCoefficientSpace) :
      Tendsto (fun n ↦ testedCharacteristic (p : Measure Ω)
        (fun ω ↦ unitTorusKernelQuadratic (k' n ω) f) 1) atTop
        (𝓝 (testedCharacteristic (p : Measure Ω)
          (fun ω ↦ unitTorusKernelQuadratic (kLim ω) f) 1)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact hChar f
  obtain ⟨A, hA, htA⟩ :=
    fourierDistribution_fixedLaw_compact (p : Measure Ω) one_le_unitTorusModeWeight u hu hhalf
  obtain ⟨B, hB, htB⟩ := unitTorusSymmetricKernel_uniform_compact_of_pairing_limit
    p k' kLim hk' hLim hChar' _ hhalf
  have hTail' (n : ℕ) : (p.map (hu.prodMk (hk' n)).aemeasurable : Measure _) (A ×ˢ B)ᶜ ≤ δ := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hu.prodMk (hk' n))
      ((hA.prod hB).isClosed.measurableSet.compl), Set.compl_prod_eq_union, preimage_union]
    have h₁ : (fun ω ↦ (u ω, k' n ω)) ⁻¹' (Aᶜ ×ˢ univ) = u ⁻¹' Aᶜ := by
      ext ω
      simp
    have h₂ : (fun ω ↦ (u ω, k' n ω)) ⁻¹' (univ ×ˢ Bᶜ) = k' n ⁻¹' Bᶜ := by
      ext ω
      simp
    rw [h₁, h₂]
    exact (measure_union_le _ _).trans ((add_le_add htA (htB n)).trans_eq δ.add_halves)
  exact ⟨A ×ˢ B, hA.prod hB, hTail' 0, fun n ↦ hTail' (n + 1)⟩

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {p : ProbabilityMeasure Ω} {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
variable (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
variable (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))

/-- In the concrete Fourier distribution space, scalar diagonal
comparisons give the tightness needed for the joint phase argument. -/
theorem canonicalLaw_tendsto_of_phases
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (C : ℝ → ℝ)
    (hDiagonal : let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
      ∀ f : UnitTorusRapidCoefficientSpace,
        Tendsto (fun ε ↦ testedCharacteristic (p : Measure Ω)
          (fun ω ↦ unitTorusKernelQuadratic (M.observed C ε ω).2 f) 1) cutoffFilter
          (𝓝 (testedCharacteristic (p : Measure Ω)
            (fun ω ↦ unitTorusKernelQuadratic (M.limit ω).2 f) 1)))
    (hMixed : let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
      ∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
        Tendsto (fun ε ↦ charFun (vectorLaw (M.originalLaw C ε) M.continuous_coordinate n : Measure _) t)
          cutoffFilter (𝓝 (charFun (vectorLaw M.limitLaw M.continuous_coordinate n : Measure _) t))) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    PAM4D.ConvergesInLaw p cutoffFilter (M.measurable_observed C) M.measurable_limit := by
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  change Tendsto (M.originalLaw C) cutoffFilter (𝓝 M.limitLaw)
  apply joint_law_of_positive_probes_of_sequence_compact M.continuous_coordinate M.injective_coordinate
    _ (fun n j a _ ↦ M.limit_exp_moments hstrength hcrit n j a) hMixed
  intro ε hε
  exact joint_fourier_compact_of_kernel_phases p (unitTorusWhiteNoise W)
    (measurable_unitTorusWhiteNoise W) (fun n ω ↦ (M.observed C (ε n) ω).2)
    (fun n ↦ measurable_snd.comp (M.measurable_observed C (ε n)))
    (fun ω ↦ (M.limit ω).2) (measurable_snd.comp M.measurable_limit)
    (fun f ↦ (hDiagonal f).comp hε)

end FixedMass
