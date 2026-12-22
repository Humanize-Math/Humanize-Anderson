import PaperAlignment.EarlierSplitComplex

/-! One shared transfer kernel and two small endpoint corrections from a joint difference estimate. Each coefficient acts on the entire admissible subspace. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3200
set_option Elab.async false

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
local notation "L₂" => Lp ℂ 2 μ


variable [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace (S × S)]
local notation "πμ" => μ.prod μ
def obsSize (μ : Measure S) (D : S × S → ℝ) (U : S × S → ℂ) :=
  ∫ u, D u * ‖U u‖ ∂μ.prod μ

theorem obs_cost (T : E →ₗ[ℝ] (S × S → ℂ))
    (h : ∀ x, Continuous (T x)) {D : S × S → ℝ} (hD : Continuous D)
    (hn : ∀ u, 0 ≤ D u) :
    Cost (fun x => obsSize μ D (T x)) := by
  let U := weighted D T
  have hc : Continuous (fun u => (D u:ℂ)) := Complex.continuous_ofReal.comp hD
  have hU (x : E) : Continuous (U x) := hc.mul (h x)
  have he : (fun x => obsSize μ D (T x)) = fun x => mass (operator U hU πμ x) := by
    funext x
    unfold obsSize mass
    apply integral_congr_ae
    filter_upwards [operator_ae (μ:=πμ) U x hU] with u hu
    rw [hu,show U x u = (D u:ℂ)*T x u from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hn u)]
  rw [he]
  exact mass_cost.compose _

theorem joint_kernel (T : E →ₗ[ℝ] (S × S → ℂ)) (V : F →ₗ[ℝ] (S × S → ℂ))
    {p : E → ℝ} {q : F → ℝ} (hp : Cost p) (hq : Cost q)
    (L : E →ₗ[ℝ] ℂ) (M : F →ₗ[ℝ] ℂ) (h : ∀ x, Continuous (T x)) (h' : ∀ y, Continuous (V y))
    {D C : S × S → ℝ} (hD : Continuous D) (hn : ∀ u, 0 ≤ D u) (hs : ∀ u, D u.swap = D u)
    (hC : Continuous C) (hn' : ∀ u, 0 ≤ C u)
    (hT : ∀ x, Hermitian (T x)) (hV : ∀ y, Hermitian (V y))
    (hL : ∀ x y, ‖L x - M y‖ ≤ obsSize μ D (T x - V y) +
      ((obsSize μ C (T x) + p x) + (obsSize μ C (V y) + q y))) :
    ∃ b : S × S → ℂ, Integrable b πμ ∧ (∀ u, ‖b u‖ ≤ 2*D u) ∧
      (∀ x, ‖L x - (∫ u, b u*T x u ∂πμ)‖ ≤ 2*(obsSize μ C (T x) + p x)) ∧
      (∀ y, ‖M y - (∫ u, b u*V y u ∂πμ)‖ ≤ 2*(obsSize μ C (V y) + q y)) := by
  let R := LinearMap.fst ℝ E F
  let W := LinearMap.snd ℝ E F
  let A := T.comp R - V.comp W
  let B := L.comp R - M.comp W
  let Z := fun z : E × F => ((obsSize μ C (T z.1) + p z.1) + (obsSize μ C (V z.2) + q z.2))
  have hz : Cost Z := ((((obs_cost (μ:=μ) T h hC hn').sum hp).compose R).sum
    (((obs_cost (μ:=μ) V h' hC hn').sum hq).compose W))
  have ha (z : E × F) : Continuous (A z) := (h z.1).sub (h' z.2)
  have he (z : E × F) : Hermitian (A z) := by
    intro u
    change T z.1 u.swap - V z.2 u.swap = conj (T z.1 u - V z.2 u)
    rw [hT z.1 u,hV z.2 u,map_sub]
  obtain ⟨b,hb,hb',hB⟩ := complex_kernel (μ:=μ) A hz B ha hD hn hs (fun z => hL z.1 z.2)
  have h0 : obsSize μ C 0 = 0 := by simp [obsSize]
  refine ⟨b,hb,hb',?_,?_⟩
  · intro x
    have hh := hB (x,0) (he _)
    change ‖L x-M 0-(∫ u, b u*(T x-V 0) u ∂πμ)‖ ≤ 2*Z (x,0) at hh
    simpa only [Z,map_zero,sub_zero,h0,hq.zero,add_zero] using hh
  intro y
  have hh := hB (0,y) (he _)
  change ‖L 0-M y-(∫ u, b u*(T 0-V y) u ∂πμ)‖ ≤ 2*Z (0,y) at hh
  simp only [Z,map_zero,zero_sub,h0,hp.zero,zero_add,Pi.neg_apply,mul_neg,integral_neg] at hh
  rw [neg_sub_neg,norm_sub_rev] at hh
  exact hh

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
