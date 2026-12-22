import Critical.AnnulusDisjoint
import Critical.AnnulusDeck
import Mathlib.MeasureTheory.Integral.Pi

/-! The finite direct sum of all initial and auxiliary noise directions. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

abbrev Directions (n : ℕ) := PiLp 2 (fun _ : Fin n => RealTorusL2)

def coord (n : ℕ) (i : ℕ) : Directions n →L[ℝ] RealTorusL2 :=
  if hi : i < n then PiLp.proj 2 (fun _ : Fin n => RealTorusL2) ⟨i,hi⟩ else 0

theorem coord_le (n i : ℕ) : ‖coord n i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul,coord]
  split
  · rename_i hi
    exact PiLp.norm_apply_le (p:=2) (β:=fun _ : Fin n => RealTorusL2) u ⟨i,hi⟩
  · simp

theorem coord_apply (u : Directions n) (i : Fin n) : coord n i u = u i := by
  rw [coord,dif_pos i.isLt]
  rfl

theorem integral_product (F : Fin n → Ω → ℂ)
    (hf : ∀ i, Measurable (F i)) :
    (∫ z, ∏ i : Fin n, F i (z i) ∂ν₀) = ∏ i, ∫ z, F i z ∂(P : Measure Ω) := by
  have he : (ν₀).map (fun z i => z (i : Fin n).val) =
      Measure.pi (fun _ : Fin n => (P : Measure Ω)) := by
    have hh := (Seed.projections_independent P).precomp (Fin.val_injective (n:=n))
    have hm : ∀ i : Fin n, AEMeasurable (fun z : ℕ → Ω => z i) ν₀ :=
      fun i => (measurable_pi_apply i.val).aemeasurable
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp hh]
    exact congrArg Measure.pi (funext fun i => (Seed.projection P i).map_eq)
  have hc : Measurable (fun z : ℕ → Ω => fun i : Fin n => z i) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hm : Measurable (fun z : Fin n → Ω => ∏ i, F i (z i)) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [← integral_map hc.aemeasurable hm.aestronglyMeasurable,he]
  letI : MeasureSpace Ω := ⟨P⟩
  haveI : IsProbabilityMeasure (volume : Measure Ω) := inferInstanceAs
    (IsProbabilityMeasure (P : Measure Ω))
  exact integral_fintype_prod_eq_prod (Fin n) F

theorem joint_char (u : Directions n) (t : ℝ) :
    testedCharacteristic ν₀ (fun z => ∑ i : Fin n, W.evaluate (u i) (z i)) t =
      centeredGaussianChar (‖u‖^2) t := by
  let F (i : Fin n) (z : Ω) : ℂ := Complex.exp ((↑(t*W.evaluate (u i) z) : ℂ)*Complex.I)
  have hm (i : Fin n) : Measurable (F i) :=
    ((Complex.measurable_ofReal.comp (measurable_const.mul (W.measurable_evaluate _))).mul_const
      Complex.I).cexp
  have hp (z : ℕ → Ω) :
      Complex.exp ((↑(t*(∑ i : Fin n, W.evaluate (u i) (z i))) : ℂ)*Complex.I) =
      ∏ i, F i (z i) := by
    rw [Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  change (∫ z, Complex.exp ((↑(t*(∑ i : Fin n, W.evaluate (u i) (z i))) : ℂ)*Complex.I) ∂ν₀) = _
  simp_rw [hp]
  rw [integral_product F hm]
  change (∏ i : Fin n, testedCharacteristic P (W.evaluate (u i)) t) = _
  simp_rw [W.testedCharacteristic_evaluate,centeredGaussianChar]
  rw [← Complex.exp_sum,PiLp.norm_sq_eq_of_L2,← Complex.ofReal_sum,← Finset.sum_div,
    Finset.sum_neg_distrib,← Finset.sum_mul]

def joint (n : ℕ) : Gauss ν₀ (Directions n) where
  read u z := ∑ i : Fin n, W.evaluate (u i) (z i)
  measurable u := Finset.measurable_sum _ fun i _ =>
    (W.measurable_evaluate _).comp (measurable_pi_apply _)
  linear u v := by
    have hh : ∀ᵐ z ∂ν₀, ∀ i : Fin n, W.evaluate (u i + v i) (z i) =
        W.evaluate (u i) (z i) + W.evaluate (v i) (z i) :=
      ae_all_iff.mpr fun i => ((Gauss.ofWhite (Seed.copy W i)).linear (u i) (v i))
    filter_upwards [hh] with z hz
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hz i
  scalar t u := by
    have hh : ∀ᵐ z ∂ν₀, ∀ i : Fin n, W.evaluate (t • u i) (z i) = t * W.evaluate (u i) (z i) :=
      ae_all_iff.mpr fun i => ((Gauss.ofWhite (Seed.copy W i)).scalar t (u i))
    filter_upwards [hh] with z hz
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hz i
  char := joint_char W

end Channel
end Critical.Tangent.Cylindrical

