import Critical.AlarmMaskKernel

/-! The screened heat kernel carries a volume-scale prefactor and
exponential decay uniformly in the chosen layer. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance maskKernelRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {w δ κ C γ M R J : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {f : UnitTorusL2}



theorem kernel_exponential {α δ B : ℝ} (ha : 0 < α) (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht : 0 < t), t = α*w^2 → 4*t ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → ∀ (x y : UnitTorus),
        ‖physicalHeatSmoothedKernel ht p.effective (x,y)‖ ≤
          C / w^6 * Real.exp (-γ*(dist x y/w)) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := diagonal_tail ha α
  obtain ⟨κ,hk,hm⟩ := matrix_transfer hd hb
  obtain ⟨M,hM,he⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β := α) ha hk.le
  refine ⟨kernelPrice C γ δ κ M,sampleRate γ κ,kernelPrice_nonneg hc.le hd hM,
    sampleRate_pos hγ hk,?_⟩
  intro w hw hu hπ t ht hl hs G hG p hU x y
  have ht' := hm hw hu hπ hG p hU
  refine kernel_cost (C := C) (γ := γ) hu hd hk ht' ht ?_ hM ?_ x y
  · intro z
    have hh := h hw hu hπ ht hl.ge hl.le hs hG z
    exact ⟨hw,hu,hc.le,hγ,hh.1,hh.2⟩
  · intro z
    have hh := he hw ht hu (by linarith only [ht,hs]) hl.ge hl.le z Set.univ MeasurableSet.univ
    rwa [restrictedTorusL2_univ,inv_pow,← div_eq_mul_inv] at hh

end Critical.Shield.Alarm.Mass
