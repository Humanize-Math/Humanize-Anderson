import Critical.MeterProjection
import PAM4D.NoiseCells
import PAM4D.NoiseLinear

/-! Gaussian chaining on a unit cube controls the supremum of a
difference of fields uniformly over a compact scale interval. -/
noncomputable section
namespace Critical.Shield.RollingNoise
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)

private theorem projection (x y : Coordinates 4) :
    dist (torusProjection4 1 x) (torusProjection4 1 y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← torusProjection4_sub]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  exact (show ‖torusProjection4 1 (x-y) j‖ ≤ ‖(x-y) j‖ from
    QuotientAddGroup.norm_mk_le_norm).trans (norm_le_pi_norm _ _)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

include ha in
theorem field_tail : ∃ K : ℝ, 0 < K ∧ ∀ (u v : Range a), u ≠ v →
    ∀ x : ℝ, 1 ≤ x →
    P {ω | K*dist u v*x < ‖φ.sample W u ω - φ.sample W v ω‖} ≤
      ENNReal.ofReal (1026*Real.exp (-(x^2))) := by
  obtain ⟨A,hA,h₁⟩ := test_lip φ ha
  obtain ⟨B,hB,h₂⟩ := mixed_test φ ha
  let L := A+3*B+1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨66*L,by positivity,?_⟩
  intro u v huv x hx
  let S := L*dist u v
  have hS : 0 < S := mul_pos hL (dist_pos.mpr huv)
  let proj := torusProjection4 1
  let Y (z : Coordinates 4) := test φ ha (u,proj z) - test φ ha (v,proj z)
  let X (z : Coordinates 4) (ω : Ω) :=
    (φ.sample W u ω (proj z)).re - (φ.sample W v ω (proj z)).re
  have he (z) : X z =ᵐ[P] W.evaluate (Y z) := by
    refine EventuallyEq.trans ?_ (W.ae_evaluate_sub _ _)
    filter_upwards [φ.sample_ae W (ha.trans_le u.property.1) (proj z),
      φ.sample_ae W (ha.trans_le v.property.1) (proj z)] with ω hu hv
    unfold X
    rw [hu,hv,Complex.ofReal_re,Complex.ofReal_re]
    rfl
  have hp : Continuous proj :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hc (ω : Ω) : Continuous (fun z => X z ω) :=
    (Complex.continuous_re.comp ((φ.sample W u ω).continuous.comp hp)).sub
      (Complex.continuous_re.comp ((φ.sample W v ω).continuous.comp hp))
  have hb (z) : ‖Y z‖ ≤ S := by
    apply (h₁ (u,proj z) (v,proj z)).trans
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact mul_le_mul_of_nonneg_right (by unfold L; linarith only [hB]) dist_nonneg
  have hd (z w) (_ : dist z w < 3*(1:ℝ)) : ‖Y z - Y w‖ ≤ S/(3*1) * dist z w := by
    apply (h₂ u v (proj z) (proj w)).trans
    refine mul_le_mul ?_ (projection _ _) dist_nonneg (by positivity)
    rw [le_div_iff₀ (by norm_num),mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by unfold L; linarith only [hA]) dist_nonneg
  refine le_trans (measure_mono ?_) (W.noiseCell4_abs_gaussian_tail Y X he hc
    zero_lt_one hS hx hb hd 0)
  intro ω hω
  have hn : 66*L*dist u v*x < ‖φ.sample W u ω - φ.sample W v ω‖ := hω
  rw [mul_assoc (66:ℝ) L] at hn
  by_contra hb'
  apply not_le_of_gt hn
  refine (ContinuousMap.norm_le _ (by have := zero_lt_one.trans_le hx; positivity)).mpr
    (fun z => ?_)
  have hz : torusRepresentative4 1 z ∈ noiseCell4 0 1 := by
    apply Set.mem_pi.mpr
    intro i _
    simpa only [torusRepresentative4,Pi.zero_apply,zero_add] using
      (AddCircle.measurableEquivIco 1 0 (z i)).2
  have hz' : |X (torusRepresentative4 1 z) ω| ≤ 66*S*x :=
    le_of_not_gt fun h => hb' ⟨_,hz,h⟩
  unfold X proj at hz'
  rw [torusProjection4_representative] at hz'
  rw [ContinuousMap.sub_apply,
    show φ.sample W u ω z - φ.sample W v ω z =
      (( (φ.sample W u ω z).re - (φ.sample W v ω z).re : ℝ) : ℂ) by
        apply Complex.ext <;> simp [φ.sample_real],Complex.norm_real,Real.norm_eq_abs]
  exact hz'

end Critical.Shield.RollingNoise
