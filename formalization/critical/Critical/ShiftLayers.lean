import Critical.ShortAt
import Critical.GapSupport

/-!
# Translation of full-mask insertions, §13

A single coupling transports the initial clipped operator and the full
spatial masks. The truncated heat commutes with translations by the
diagonal invariance of its cutoff. No compatibility of the partially
activated Bernoulli masks is used.
-/

noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Modes Readout Screen
open scoped FixedMass InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N B ξ a : ℝ} (b : Record.Band φ W N B ξ a)

structure ShiftLayers : Prop where
  heat : ∀ i < b.layers.k, ∀ z x y : UnitTorus,
    (b.layers.layer i).χ (x-z,y-z) = (b.layers.layer i).χ (x,y)
  coupling : ∀ z : UnitTorus, ∃ π : Measure ((Ω × ℝ) × (Ω × ℝ)),
    π.map Prod.fst = (normalProduct P : Measure (Ω × ℝ)) ∧
    π.map Prod.snd = (normalProduct P : Measure (Ω × ℝ)) ∧
    ∀ᵐ x ∂π, (∀ u : UnitTorusDomain,
      (b.atLayer 0).A x.2 (b.p.translateDomain z u) =
        torusTranslationIsometry z ((b.atLayer 0).A x.1 u)) ∧
      ∀ i < b.layers.k, (b.layers.layer i).K (fun _ => true) x.2 =
        torusTranslateOperator z ((b.layers.layer i).K (fun _ => true) x.1)

namespace ShiftLayers
variable {b}

private theorem sub_preserving (z : UnitTorus) :
    MeasurePreserving (fun x : UnitTorus => x-z) volume volume := by
  simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
    measurePreserving_add_right (volume : Measure UnitTorus) (-z)

section Layer
variable {n : ℕ} (l : CutLayer Ω n) (z : UnitTorus)

private theorem heat_kernel (f : UnitTorusL2) :
    ⇑(l.Φ f) =ᵐ[(volume : Measure UnitTorus)]
      boundedIntegralKernelFn volume (CutHeat.kernel l.σ l.χ) f := by
  unfold CutLayer.Φ CutHeat.operator
  exact boundedIntegralKernelOperator_coe _ _ _ _

/-- Substitution in the actual bounded integral kernel. -/
theorem heat_apply (hc : ∀ x y, l.χ (x-z,y-z) = l.χ (x,y)) (f : UnitTorusL2) :
    l.Φ (torusTranslationIsometry z f) = torusTranslationIsometry z (l.Φ f) := by
  apply Lp.ext
  filter_upwards [heat_kernel l (torusTranslationIsometry z f),
    torusTranslationIsometry_coe z (l.Φ f),
    (sub_preserving z).quasiMeasurePreserving.ae (heat_kernel l f)] with x hx ht hy
  rw [hx,ht,hy]
  unfold boundedIntegralKernelFn
  conv_rhs => rw [← integral_sub_right_eq_self _ z]
  apply integral_congr_ae
  filter_upwards [torusTranslationIsometry_coe z f] with y hf
  have he : CutHeat.kernel l.σ l.χ (x-z,y-z) = CutHeat.kernel l.σ l.χ (x,y) := by
    simp only [CutHeat.kernel,hc,torusHeatKernel,sub_sub_sub_cancel_right]
  rw [hf,he]

theorem adjoint_apply (hc : ∀ x y, l.χ (x-z,y-z) = l.χ (x,y)) (u : UnitTorusL2) :
    l.Φ.adjoint (torusTranslationIsometry z u) = torusTranslationIsometry z (l.Φ.adjoint u) := by
  apply ext_inner_right ℂ
  intro v
  obtain ⟨x,rfl⟩ := (torusTranslationIsometry z).surjective v
  rw [ContinuousLinearMap.adjoint_inner_left,heat_apply l z hc,
    LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left]

/-- Covariance of the positive correction needs only the full mask. -/
theorem correction_apply {x y : Ω} (hc : ∀ u v, l.χ (u-z,v-z) = l.χ (u,v))
    (hk : l.K (fun _ => true) y = torusTranslateOperator z (l.K (fun _ => true) x))
    (f : UnitTorusL2) :
    l.U (fun _ => true) y (torusTranslationIsometry z f) =
      torusTranslationIsometry z (l.U (fun _ => true) x f) := by
  simp only [CutLayer.U,correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    heat_apply l z hc,hk,torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply,
    adjoint_apply l z hc,map_smul]

end Layer

/-- A spatial cutoff chosen by torus distance satisfies the required
diagonal invariance independently of its profile. -/
theorem radial {χ : UnitTorus × UnitTorus → ℝ} (g : ℝ → ℝ)
    (hg : ∀ x y, χ (x,y) = g (dist x y)) (z x y : UnitTorus) :
    χ (x-z,y-z) = χ (x,y) := by
  rw [hg,hg,dist_sub_right]

/-- Translating the raw activation and its offset translates the
smoothed mask. The pointwise activation may be merely measurable. -/
theorem activation (z : UnitTorus) {m n : C(UnitTorus,ℝ)}
    (l : Activation m) (r : Activation n) (hψ : r.ψ = l.ψ)
    (hρ : ∀ x y, r.ρ (x,y) = l.ρ (x-z,y-z))
    (hF : ∀ᵐ y ∂(volume : Measure UnitTorus), r.F y = l.F (y-z))
    (hj : ∀ x, r.j₀ x = l.j₀ (x-z)) (x : UnitTorus) :
    n x = m (x-z) := by
  have he : (∫ y, r.ρ (x,y)*r.F y ∂(volume : Measure UnitTorus)) =
      ∫ y, l.ρ (x-z,y)*l.F y ∂(volume : Measure UnitTorus) := by
    conv_rhs => rw [← integral_sub_right_eq_self _ z]
    apply integral_congr_ae
    filter_upwards [hF] with y hy
    rw [hρ,hy]
  rw [r.convolution,l.convolution,hψ,he,hj]

/-- The mask relation for actual continuous real multiplication operators. -/
theorem mask (z : UnitTorus) {m n : C(UnitTorus,ℝ)} (hm : ∀ x, n x = m (x-z)) :
    multiplication n = torusTranslateOperator z (multiplication m) := by
  rw [multiplication,multiplication,torusTranslateOperator_multiplication]
  apply congrArg torusMultiplication
  apply ContinuousMap.ext
  intro x
  exact congrArg Complex.ofReal (hm x)

/-- Obtain the two operator conditions from the translated clipped field
and the translated scalar masks on a common coupling. -/
theorem of_fields (F : Ω × ℝ → C(UnitTorus,ℂ))
    (m : ℕ → Ω × ℝ → C(UnitTorus,ℝ))
    (hc : ∀ i < b.layers.k, ∀ z x y : UnitTorus,
      (b.layers.layer i).χ (x-z,y-z) = (b.layers.layer i).χ (x,y))
    (hF : ∀ᵐ x ∂(normalProduct P : Measure (Ω × ℝ)),
      (b.atLayer 0).A x = b.p.operator (F x))
    (hm : ∀ᵐ x ∂(normalProduct P : Measure (Ω × ℝ)), ∀ i < b.layers.k,
      (b.layers.layer i).K (fun _ => true) x = multiplication (m i x))
    (hp : ∀ z : UnitTorus, ∃ π : Measure ((Ω × ℝ) × (Ω × ℝ)),
      π.map Prod.fst = (normalProduct P : Measure (Ω × ℝ)) ∧
      π.map Prod.snd = (normalProduct P : Measure (Ω × ℝ)) ∧
      ∀ᵐ x ∂π, (∀ u, F x.2 u = F x.1 (u-z)) ∧
        ∀ i < b.layers.k, ∀ u, m i x.2 u = m i x.1 (u-z)) : ShiftLayers b := by
  refine ⟨hc,fun z => ?_⟩
  obtain ⟨π,hl,hr,ht⟩ := hp z
  have p : MeasurePreserving Prod.fst π (normalProduct P : Measure (Ω × ℝ)) :=
    ⟨measurable_fst,hl⟩
  have q : MeasurePreserving Prod.snd π (normalProduct P : Measure (Ω × ℝ)) :=
    ⟨measurable_snd,hr⟩
  refine ⟨π,hl,hr,?_⟩
  filter_upwards [ht,p.quasiMeasurePreserving.ae hF,q.quasiMeasurePreserving.ae hF,
    p.quasiMeasurePreserving.ae hm,q.quasiMeasurePreserving.ae hm] with x hx h₁ h₂ h₃ h₄
  constructor
  · intro u
    have he : F x.2 = Record.Point.translateField z (F x.1) := ContinuousMap.ext hx.1
    rw [h₁,h₂,he,b.p.operator_translate]
  · intro i hi
    rw [h₃ i hi,h₄ i hi]
    exact mask z (hx.2 i hi)

private theorem update (he : PositiveEnd.Evolution b) (x : Ω × ℝ)
    (i : ℕ) (hi : i < b.layers.k) (u : UnitTorusDomain) :
    (b.atLayer (i+1)).A x u = (b.atLayer i).A x u +
      (b.layers.layer i).U (fun _ => true) x (u:UnitTorusL2) := by
  obtain ⟨h,_⟩ := he x
  rw [Record.Band.atLayer,← h.join i hi,
    (b.layers.layer i).full_apply x (h.amplitude i hi) u,
    (b.layers.layer i).full_U x (h.amplitude i hi)]

/-- Both coordinates follow the same list of full-mask updates. -/
theorem stages (h : ShiftLayers b) (he : PositiveEnd.Evolution b)
    {z : UnitTorus} {x y : Ω × ℝ}
    (h₀ : ∀ u : UnitTorusDomain, (b.atLayer 0).A y (b.p.translateDomain z u) =
      torusTranslationIsometry z ((b.atLayer 0).A x u))
    (hk : ∀ i < b.layers.k, (b.layers.layer i).K (fun _ => true) y =
      torusTranslateOperator z ((b.layers.layer i).K (fun _ => true) x)) :
    ∀ i ≤ b.layers.k, ∀ u : UnitTorusDomain,
      (b.atLayer i).A y (b.p.translateDomain z u) =
        torusTranslationIsometry z ((b.atLayer i).A x u) := by
  intro i hi
  induction i with
  | zero => exact h₀
  | succ i ih =>
    intro u
    rw [update he y i hi,update he x i hi,ih (Nat.le_of_succ_le hi),
      b.p.translateDomain_coe,correction_apply _ z (h.heat i hi z) (hk i hi),map_add]

theorem terminal (h : ShiftLayers b) (he : PositiveEnd.Evolution b) :
    TerminalCovariant b := by
  intro z
  obtain ⟨π,hl,hr,ht⟩ := h.coupling z
  exact ⟨π,hl,hr,ht.mono fun _ hx => h.stages he hx.1 hx.2 _ le_rfl⟩

end ShiftLayers
end Critical.ShortTest

