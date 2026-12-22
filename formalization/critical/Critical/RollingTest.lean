import Critical.RollingLip

/-! Continuity of the white noise evaluated at the moving mollifier.
The chosen continuous field for each fixed scale agrees with this
joint version simultaneously at any countable list of scales. -/
noncomputable section
namespace Critical.Shield.RollingNoise
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)

def test (ha : 0 < a) (p : Domain a) : RealTorusL2 :=
  φ.test (ha.trans_le p.1.property.1) p.2

theorem test_apply (p : Domain a) :
    (test φ ha p : UnitTorus → ℝ) =ᵐ[volume] fun y => kernel φ p.1 (p.2-y) :=
  microscopicNoiseTest_coe (ha.trans_le p.1.property.1) φ.radius_nonneg
    φ.smooth.continuous.measurable φ.support φ.bounded p.2

theorem test_lip : ∃ K : ℝ, 0 ≤ K ∧
    ∀ p q : Domain a, ‖test φ ha p - test φ ha q‖ ≤ K * dist p q := by
  obtain ⟨A,hA,h⟩ := kernel_scale φ ha
  obtain ⟨B,hB,g⟩ := kernel_space φ ha
  let V := (measureUnivNNReal (volume : Measure UnitTorus) : ℝ) ^ ((2:ℝ≥0∞).toReal)⁻¹
  refine ⟨V*(A+B),by unfold V; positivity,fun p q => ?_⟩
  rw [mul_assoc]
  apply Lp.norm_le_of_ae_bound (by positivity)
  filter_upwards [Lp.coeFn_sub (test φ ha p) (test φ ha q),test_apply φ ha p,
    test_apply φ ha q] with y hy hp hq
  rw [hy,Pi.sub_apply,hp,hq,← dist_eq_norm,add_mul]
  refine (dist_triangle _ (kernel φ q.1 (p.2-y)) _).trans (add_le_add ?_ ?_)
  · exact (h p.1 q.1 _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hA)
  · refine (g _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [dist_sub_right]
    exact le_max_right _ _

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

include ha in
theorem sample_cont (hu : a ≤ 1) {ε : ℝ → ℝ} {D : Set ℝ} (hd : D.Countable)
    (he : ContinuousOn ε D) (hs : ∀ x ∈ D, ε x ∈ Range a) :
    ∀ᵐ ω ∂P, ContinuousOn (fun x => φ.sample W (ε x) ω) D := by
  let u (x : D) : Range a := ⟨ε x,hs _ x.property⟩
  have hc : Continuous u := (continuousOn_iff_continuous_restrict.mp he).subtype_mk _
  obtain ⟨K,hK,hl⟩ := test_lip φ ha
  obtain ⟨Z,_,hv,hz⟩ := continuous_version W hK (show (0:ℝ) < 2 by norm_num) hl
    (J := fun n => Fin (4^n) × (Fin 4 → Fin (4^n))) (point hu) (cover ha hu) card
  let y := TopologicalSpace.denseSeq UnitTorus
  have heq (x : D) (j : ℕ) :
      ∀ᵐ ω ∂P, φ.sample W (ε x) ω (y j) = (Z ((u x,y j),ω) : ℂ) := by
    filter_upwards [φ.sample_ae W (ha.trans_le (u x).property.1) (y j),
      hv (u x,y j)] with ω h₁ h₂
    exact h₁.trans (congrArg Complex.ofReal h₂.symm)
  letI : Countable D := hd.to_subtype
  filter_upwards [hz,ae_all_iff.mpr (fun x => ae_all_iff.mpr (heq x))] with ω hw hh
  rw [continuousOn_iff_continuous_restrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hg (x : D) :
      (φ.sample W (ε x) ω : UnitTorus → ℂ) = fun v => (Z ((u x,v),ω):ℂ) := by
    refine (TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
      (φ.sample W (ε x) ω).continuous
      (Complex.continuous_ofReal.comp (hw.comp (continuous_const.prodMk continuous_id))) ?_
    exact funext (hh x)
  exact (Complex.continuous_ofReal.comp
    (hw.comp ((hc.comp continuous_fst).prodMk continuous_snd))).congr
      (fun p => (congrFun (hg p.1) p.2).symm)

end Critical.Shield.RollingNoise
