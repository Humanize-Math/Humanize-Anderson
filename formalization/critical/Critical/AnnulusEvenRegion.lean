import Critical.AnnulusEvenPrimitive
import Critical.AnnulusSquareCost
import Critical.AnnulusScalarLaw

/-! The auxiliary scalar is independent of the local primitive. This keeps
the moment exponent unchanged in the second part of the displacement. -/
noncomputable section
namespace Critical.Tangent.Region
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option maxHeartbeats 165000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
local notation "γ" => gaussianReal 0 1

variable (b : Region μ Y N U)

def gaussianCost (k : ℕ) := Turn.stop^(2*k) * ∫ t : ℝ, ‖t‖^(2*k) ∂γ

theorem gaussianCost_nn (k : ℕ) : 0 ≤ gaussianCost k := by
  have := Turn.stop_nonneg
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

private theorem push_integral {Z S : Type} [MeasurableSpace Z] [MeasurableSpace S]
    {μ : Measure Z} {ν : Measure S} {f : Z → S} {g : S → ℝ} (h : MeasurePreserving f μ ν)
    (hg : AEStronglyMeasurable g ν) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg).symm

theorem transfer_even (k : ℕ) (hk : Integrable (fun z => Y z ^ (2*k)) μ) :
    Integrable (fun z => b.y z ^ (2*k)) b.ν ∧
      (∫ z, Y z ^ (2*k) ∂μ) = ∫ z, b.y z ^ (2*k) ∂b.ν := by
  have h₁ : MeasurePreserving Prod.fst (b.ν.prod γ) b.ν :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have he : (fun p => Y (b.sample p) ^ (2*k)) =ᵐ[b.ν.prod γ] (fun p => b.y p.1 ^ (2*k)) :=
    b.disjoint.mono fun _ hz => by dsimp only; rw [hz.1]
  have hm := (b.measurable.pow_const (2*k)).aestronglyMeasurable (μ:=b.ν)
  have hc := (b.law.integrable_comp hk.aestronglyMeasurable).mpr hk
  exact ⟨(h₁.integrable_comp hm).mp (hc.congr he),
    (push_integral b.law hk.aestronglyMeasurable).symm.trans
      ((integral_congr_ae he).trans (push_integral h₁ hm))⟩

theorem primitive_even {k : ℕ} (hk : k ≠ 0) (hr : b.Regular)
    (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖) (hY : Integrable (fun z => Y z ^ (2*k)) μ) :
    Integrable (fun z => ‖N z‖ ^ (2*k) * ‖U z‖^(2*k)) μ ∧
      (∫ z, ‖N z‖ ^ (2*k) * ‖U z‖^(2*k) ∂μ) ≤ gaussianCost k * ∫ z, Y z ^ (2*k) ∂μ := by
  letI := hr.2.2.2
  obtain ⟨hm,hb⟩ := b.transfer_even k hY
  let v := b.r.primitive (Turn.stamp b.W) b.y
  obtain ⟨hv,he⟩ := b.r.primitive_even (Turn.stamp b.W) k (Turn.stamp_norm b.W)
    b.measurable b.second hm
  have hu : AEStronglyMeasurable (fun z => ‖N z‖ ^ (2*k) * ‖U z‖^(2*k)) μ :=
    ((hr.2.1.norm.pow_const _).aestronglyMeasurable (μ:=μ)).mul (hr.2.2.1.norm.pow _)
  have hh : (fun p => ‖N (b.sample p)‖^(2*k) * ‖U (b.sample p)‖^(2*k)) =ᵐ[b.ν.prod γ]
      (fun p => ‖v p.1‖^(2*k) * ‖p.2‖^(2*k)) := by
    filter_upwards [b.disjoint,b.representation] with p hp hv'
    rw [hp.2,hv',hi,mul_comm]
  have hg := (Cylindrical.Channel.standard_moments (2*k)).integrable_norm_pow
    (mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk)
  refine ⟨(b.law.integrable_comp hu).mp ((hv.mul_prod hg).congr hh.symm),?_⟩
  rw [←push_integral b.law hu,integral_congr_ae hh,integral_prod_mul (fun z => ‖v z‖^(2*k)) (fun t : ℝ => ‖t‖^(2*k)),hb,gaussianCost]
  unfold v
  exact (mul_le_mul_of_nonneg_right he
    (integral_nonneg (μ:=γ) (f:=fun t : ℝ => ‖t‖^(2*k)) fun _ => by positivity)).trans_eq
      (by ring)

end Critical.Tangent.Region
