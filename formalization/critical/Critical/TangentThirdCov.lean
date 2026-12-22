import Critical.TangentThirdGauss

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCubicCovFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCubicCovTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Tangent.Cubic (avg triple)
local notation "e" => torusOperatorMode 1
variable {W} {Z U V : Ω → ℂ}

private theorem mixed_product {T : Type} [MeasurableSpace T] (ρ : Measure T)
    (u v a b : T → ℝ)
    (hua : Integrable (fun z => u z * a z) ρ) (hub : Integrable (fun z => u z*b z) ρ)
    (hva : Integrable (fun z => v z * a z) ρ) (hvb : Integrable (fun z => v z*b z) ρ) :
    (∫ z, ((u z:ℂ)+Complex.I*v z)*((a z:ℂ)+Complex.I*b z) ∂ρ) =
      (∫ z, u z*a z ∂ρ:ℝ) + Complex.I*(∫ z, u z*b z ∂ρ:ℝ) +
      Complex.I*(∫ z, v z*a z ∂ρ:ℝ) - (∫ z, v z*b z ∂ρ:ℝ) := by
  have he (z) : ((u z:ℂ)+Complex.I*v z)*((a z:ℂ)+Complex.I*b z) =
      (↑(u z*a z):ℂ) + Complex.I*(↑(u z*b z):ℂ) +
      Complex.I*(↑(v z*a z):ℂ) - (↑(v z*b z):ℂ) := by
    push_cast
    linear_combination (v z:ℂ)*b z * Complex.I_sq
  simp_rw [he]
  have h₁ : Integrable (fun z => (↑(u z*a z):ℂ) + Complex.I*(↑(u z*b z):ℂ)) ρ :=
    hua.ofReal.add (hub.ofReal.const_mul Complex.I)
  have h₂ : Integrable (fun z => (↑(u z*a z):ℂ) + Complex.I*(↑(u z*b z):ℂ) +
      Complex.I*(↑(v z*a z):ℂ)) ρ := h₁.add (hva.ofReal.const_mul Complex.I)
  have t₁ : Integrable (fun z => (↑(u z*a z):ℂ)) ρ := hua.ofReal
  have t₂ : Integrable (fun z => Complex.I*(↑(u z*b z):ℂ)) ρ := hub.ofReal.const_mul Complex.I
  have t₃ : Integrable (fun z => Complex.I*(↑(v z*a z):ℂ)) ρ := hva.ofReal.const_mul Complex.I
  have t₄ : Integrable (fun z => (↑(v z*b z):ℂ)) ρ := hvb.ofReal
  rw [integral_sub h₂ t₄,integral_add h₁ t₃,integral_add t₁ t₂]
  simp only [integral_const_mul,integral_complex_ofReal]

private theorem pair_component (u v : RealTorusL2) :
    Integrable (fun z => u z*v z) ν ∧ (∫ z, u z*v z ∂ν) = ⟪u,v⟫_ℝ := by
  rw [real_inner_comm,MeasureTheory.L2.inner_def]
  exact ⟨MeasureTheory.L2.integrable_inner (𝕜 := ℝ) v u,rfl⟩

theorem Couples.cov (hx : Couples W X f) (hy : Couples W Y g) :
    avg μ (X*Y) = ∫ z, f z*g z ∂ν := by
  obtain ⟨a,b,ha,hf⟩ := hx
  obtain ⟨c,d,hc,hg⟩ := hy
  have h (u v : RealTorusL2) := (whiteNoise_terminal_memLp_two W u).integrable_mul
    (whiteNoise_terminal_memLp_two W v)
  simp only [avg,Pi.mul_apply]
  rw [integral_congr_ae (ha.mul hc)]
  have he : (fun z => f z * g z) =ᵐ[ν]
      fun z => ((a z:ℂ)+Complex.I*b z)*((c z:ℂ)+Complex.I*d z) := by
    filter_upwards [hf,hg] with x hc hd
    rw [hc,hd]
  rw [integral_congr_ae he]
  change (∫ z, ((W.evaluate a z:ℂ)+Complex.I*W.evaluate b z)*
      ((W.evaluate c z:ℂ)+Complex.I*W.evaluate d z) ∂μ) = _
  rw [mixed_product _ _ _ _ _ (h _ _) (h _ _) (h _ _) (h _ _),
    mixed_product _ _ _ _ _ (pair_component a c).1 (pair_component a d).1
      (pair_component b c).1 (pair_component b d).1,
    (pair_component a c).2,(pair_component a d).2,(pair_component b c).2,(pair_component b d).2]
  simp only [W.integral_product_pair]

theorem Couples.diagonal {a b : ℂ} {j k : I}
    (hx : Couples W X (a • e j)) (hy : Couples W Y (b • e k)) :
    avg μ (X*Y) = if -j = k then a*b else 0 := by
  have he : avg μ (X*Y) = a*b*⟪e (-j),e k⟫_ℂ := by
    rw [hx.cov hy,MeasureTheory.L2.inner_def,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul a (e j),Lp.coeFn_smul b (e k),torusOperatorMode_coe (L := 1) j,
      torusOperatorMode_coe (L := 1) (-j)] with x ha hb hj hk
    simp only [ha,hb,Pi.smul_apply,smul_eq_mul,hj,hk,RCLike.inner_apply,
      torusOperatorModeFn_unit_neg]
    simp
    ring
  rw [he]
  split
  · rename_i h; rw [h,inner_self_eq_norm_sq_to_K,
      (torusOperatorMode_orthonormal 1).norm_eq_one]; simp
  · rename_i h; rw [(torusOperatorMode_orthonormal 1).inner_eq_zero h,mul_zero]

end Critical.Trajectory.FirstContact.Outer.Start
