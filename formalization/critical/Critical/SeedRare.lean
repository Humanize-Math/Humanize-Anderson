import Critical.RecordField

/-! Initial clipping of the actual residual-plus-constant field.
The event of a change is measurable on the continuous sample space.
Resampling preserves its probability, and comparison with strength
2π makes the estimate uniform over the allowed moving strengths. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

private def failure (B : ℝ) (i : Cutoff) : Set FieldSample :=
  {g | clampedPotential B i.strength i.ε g ≠ rawPotential i.strength i.ε g}

private theorem failure_measurable (B : ℝ) (i : Cutoff) : MeasurableSet (failure B i) := by
  let E (z : UnitTorus) := {g : FieldSample |
    clampedPotential B i.strength i.ε g z = rawPotential i.strength i.ε g z}
  have he (z : UnitTorus) : IsClosed (E z) := by
    have hc : Continuous (fun g : FieldSample => coupling i.strength i.ε * (g z).re) :=
      continuous_const.mul (Complex.continuous_re.comp (continuous_eval_const z))
    exact isClosed_eq (Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min hc))) (Complex.continuous_ofReal.comp hc)
  have heq : failure B i = (⋂ z, E z)ᶜ := by
    ext g
    change (clampedPotential B i.strength i.ε g ≠ rawPotential i.strength i.ε g) ↔
      g ∉ ⋂ z, E z
    constructor
    · exact fun hg hm => hg (ContinuousMap.ext (fun z => Set.mem_iInter.mp hm z))
    · exact fun hm hg => hm (Set.mem_iInter.mpr fun z => DFunLike.congr_fun hg z)
  rw [heq]
  exact (isClosed_iInter he).isOpen_compl.measurableSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem bad_measurable (B : ℝ) (i : Cutoff) :
    MeasurableSet {x | clampedPotential B i.strength i.ε (Resampling.field φ W i x) ≠
      rawPotential i.strength i.ε (Resampling.field φ W i x)} :=
  (failure_measurable B i).preimage (Resampling.field_measurable φ W i)

theorem rare {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℝ, ∀ i : Cutoff, N₀ ≤ i.length →
      i.strength ≤ 2*Real.pi →
      (normalProduct P : Measure (Ω × ℝ)).real
        {x | clampedPotential B i.strength i.ε (Resampling.field φ W i x) ≠
          rawPotential i.strength i.ε (Resampling.field φ W i x)} ≤
            Real.exp (-a*i.length) := by
  obtain ⟨B,hB,ht⟩ := φ.truncation_error W (show 0 < 2*Real.pi by positivity) ha
  have he : Tendsto (fun N : ℝ => Real.exp (-N)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
      Eventually.of_forall fun _ => Real.exp_pos _⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (he.eventually ht)
  refine ⟨B,hB,N₀,?_⟩
  intro i hi hs
  have h := hN₀ i.length hi
  have heps : Real.exp (-i.length) = i.ε := by
    rw [Real.exp_neg,show Real.exp i.length = 1/i.ε from
      Real.exp_log (one_div_pos.mpr i.positive),one_div,inv_inv]
  rw [heps] at h
  change ((normalProduct P : Measure (Ω × ℝ))
    (Resampling.field φ W i ⁻¹' failure B i)).toReal ≤ _
  rw [Resampling.event φ W i (failure_measurable B i)]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ((measure_mono ?_).trans h)
  intro ω hω hfix
  apply hω
  refine (clampedPotential_eq_iff hB.le _).mpr ?_
  intro z
  have hb := (clampedPotential_eq_iff hB.le _).mp hfix z
  have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hg' : coupling i.strength i.ε ≤ coupling (2 * Real.pi) i.ε :=
    div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
  rw [abs_mul,abs_of_nonneg (hg.le.trans hg')] at hb
  rw [abs_mul,abs_of_pos hg]
  exact (mul_le_mul_of_nonneg_right hg' (abs_nonneg _)).trans hb

end Critical.Seed

