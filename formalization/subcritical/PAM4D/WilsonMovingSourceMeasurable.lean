import PAM4D.WilsonPhysicalWeightedDuhamel

/-!
# Joint measurability of the local source at its own moving radius
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 650000 in
private theorem wilsonHeat_measurable_comp {S : Type*} [MeasurableSpace S]
    {a : S → ℝ} {d : S → T} (ha : Measurable a) (hd : Measurable d) :
    Measurable (fun q ↦ (compactTorusHeat4 L (a q) (d q) : ℂ)) := by
  let e (q : S) : ℝ × T := (a q, d q)
  have he : Measurable e := ha.prodMk hd
  let H (q : ℝ × T) : ℝ := compactTorusHeat4 L q.1 q.2
  have hH : Measurable H := compactTorusHeat4_joint_measurable L
  have hC : Measurable (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal.measurable
  change Measurable ((fun x : ℝ ↦ (x : ℂ)) ∘ (H ∘ e))
  exact hC.comp (hH.comp he)

set_option maxHeartbeats 850000 in
theorem wilsonExteriorHeatTransport_measurable_family {S I : Type*} [MeasurableSpace S] [Fintype I]
    {a : S → ℝ} (ha : Measurable a) {F : S × (I → T) → ℂ} (hF : Measurable F) :
    Measurable (fun q : S × (I → T) ↦ wilsonExteriorHeatTransport (a q.1) (fun z ↦ F (q.1,z)) q.2) := by
  let Z := I → T
  let s (q : (S × Z) × Z) := q.1.1
  let x (q : (S × Z) × Z) := q.1.2
  let y (q : (S × Z) × Z) := q.2
  have hs : Measurable s := measurable_fst.comp measurable_fst
  have hx : Measurable x := measurable_snd.comp measurable_fst
  have hy : Measurable y := measurable_snd
  have hK (i : I) : Measurable (fun q : (S × Z) × Z ↦ (compactTorusHeat4 L (a (s q)) (x q i - y q i) : ℂ)) := by
    have hEval : Measurable (fun z : Z ↦ z i) := measurable_pi_apply i
    have hx₀ : Measurable (fun q : (S × Z) × Z ↦ x q i) := hEval.comp hx
    have hy₀ : Measurable (fun q : (S × Z) × Z ↦ y q i) := hEval.comp hy
    have hSub : Measurable (fun q : (S × Z) × Z ↦ x q i - y q i) := hx₀.sub hy₀
    have hTime : Measurable (fun q : (S × Z) × Z ↦ a (s q)) := ha.comp hs
    exact wilsonHeat_measurable_comp (L := L) hTime hSub
  let g (q : (S × Z) × Z) := wilsonExteriorHeatKernel (a (s q)) (x q) (y q) * F (s q, y q)
  have hKernel : Measurable (fun q : (S × Z) × Z ↦ wilsonExteriorHeatKernel (a (s q)) (x q) (y q)) := by
    unfold wilsonExteriorHeatKernel
    exact Finset.measurable_prod _ (fun i _ ↦ hK i)
  have hM : Measurable g := hKernel.mul (hF.comp (hs.prodMk hy))
  change Measurable (fun q : S × Z ↦ ∫ z : Z, g (q,z))
  exact (hM.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Z))).measurable

set_option maxHeartbeats 650000 in
theorem endpointAnchoredNorm_measurable_family {S I : Type*} [MeasurableSpace S] [Fintype I]
    (i : I) (p : ℕ) {r : S → ℝ} (hr : Measurable r) {F : S × (I → T) → ℂ} (hF : Measurable F)
    (hFS : ∀ s a z, F (s, (fun j ↦ a + z j)) = F (s,z)) :
    Measurable (fun s ↦ endpointAnchoredNorm (r s) p (fun z ↦ F (s,z))) := by
  let Z := OtherEndpoint i → T
  let b (z : Z) := Metric.diam (insert 0 (Set.range z))
  have hbEq : (fun z : Z ↦ (relativeEndpointWeight 1 1 z).toReal - 1) = b := by
    funext z
    change (ENNReal.ofReal ((1 + b z / 1) ^ ((1 : ℕ) : ℝ))).toReal - 1 = b z
    rw [Real.rpow_natCast, pow_one, div_one, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hb : Measurable b := hbEq ▸ ((relativeEndpointWeight_measurable (L := L) 1 1).ennreal_toReal.sub_const 1)
  let embed (z : Z) : I → T := fillEndpoint i 0 z
  have hE : Measurable embed := (measurable_fillEndpoint i).comp (measurable_const.prodMk measurable_id)
  let g (q : S × Z) := relativeEndpointWeight (r q.1) p q.2 * ‖F (q.1, embed q.2)‖ₑ
  have hM₀ : Measurable (fun q : S × Z ↦ relativeEndpointWeight (r q.1) p q.2) := by
    change Measurable (fun q : S × Z ↦ ENNReal.ofReal ((1 + b q.2 / r q.1) ^ (p : ℝ)))
    simp only [Real.rpow_natCast]
    exact ((measurable_const.add ((hb.comp measurable_snd).div (hr.comp measurable_fst))).pow_const p).ennreal_ofReal
  have hM : Measurable g := hM₀.mul (hF.comp (measurable_fst.prodMk (hE.comp measurable_snd))).enorm
  have hEq : (fun s ↦ endpointAnchoredNorm (r s) p (fun z ↦ F (s,z))) = (fun s ↦ ∫⁻ z : Z, g (s,z)) := by
    funext s
    exact endpointAnchoredNorm_eq_relative (r s) p _ (hF.comp (measurable_const.prodMk measurable_id)) (hFS s) i
  exact hEq.symm ▸ hM.lintegral_prod_right'

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
local notation "Z" => (V × Bool → PAMTorus L)

set_option maxHeartbeats 850000 in
theorem wilsonLogEndpointSource_indicator_measurable (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hδ : 0 < δ) (ht : t ≤ wilsonFullEnd ε ρ γ) (root : V) :
    let D := wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
    Measurable ((Ioo 0 t ×ˢ (univ : Set Z)).indicator (uncurry D)) := by
  intro D
  let r := wilsonLogRadius ε
  let Φ := wilsonHeatTime ε ρ γ
  let j (v : ℝ) := wilsonClockJacobian ρ γ (Φ v)
  let b := δ * ε ^ 2 / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let a (v : ℝ) := δ * r v ^ 2 - b
  have hrM : Measurable r := measurable_const.mul Real.measurable_exp
  have ha : Measurable a := (measurable_const.mul (hrM.pow_const 2)).sub_const b
  let U : Set (ℝ × Z) := Ioo 0 t ×ˢ univ
  let S : Set (ℝ × Z) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let D₀ (q : ℝ × Z) := j q.1 • S.indicator
    (wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n hb A) (Φ q.1,q.2)
  have hD₀ : Measurable D₀ :=
    wilsonFrozenTargetEndpointSource_measurable hu huRe m hG hQ M n hn hb A hAM hMom ε ρ γ
  let F (q : ℝ × Z) := wilsonExteriorHeatTransport (a q.1) (fun z ↦ D₀ (q.1,z)) q.2
  have hF : Measurable F := wilsonExteriorHeatTransport_measurable_family ha hD₀
  have hSame : U.indicator (uncurry D) = U.indicator F := by
    funext q
    by_cases hq : q ∈ U
    · rw [indicator_of_mem hq, indicator_of_mem hq]
      have hv : q.1 ∈ Ioo 0 t := hq.1
      have hΦ : 0 < Φ q.1 := wilsonHeatTime_pos hε hγ (hv.2.trans_le ht)
      have hrv : ε ≤ r q.1 := by
        change ε ≤ ε * Real.exp q.1
        exact le_mul_of_one_le_right hε.le (Real.one_le_exp_iff.mpr hv.1.le)
      have ha₀ : 0 < a q.1 := by
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hrv 2) hδ.le
        dsimp only [a, b]
        linarith only [h, show 0 < δ * ε ^ 2 by positivity]
      have hAdd : a q.1 + b = δ * r q.1 ^ 2 := sub_add_cancel _ _
      let Θ (w : Z) := wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n hb A (Φ q.1,w)
      have hD₀_eq : (fun z ↦ D₀ (q.1,z)) = fun z ↦ (j q.1 : ℂ) * Θ z := by
        funext z
        have hz : (Φ q.1, z) ∈ S := ⟨hΦ, mem_univ _⟩
        change j q.1 • S.indicator _ (Φ q.1,z) = _
        rw [indicator_of_mem hz, Complex.real_smul]
      change D q.1 q.2 = wilsonExteriorHeatTransport (a q.1) (fun z ↦ D₀ (q.1,z)) q.2
      rw [hD₀_eq, wilsonExteriorHeatTransport_const_mul]
      have hT := wilsonStochasticEndpointTangent_heatTransport hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
        hu huRe m hG hQ M n hn ha₀ hb hΦ root q.2
      change wilsonExteriorHeatTransport (a q.1) Θ q.2 = _ at hT
      rw [hT]
      change (j q.1 : ℂ) * wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n
        (mul_pos hδ (pow_pos (wilsonLogRadius_pos hε q.1) 2)) A (Φ q.1,q.2) = _
      congr 2
      exact hAdd.symm
    · rw [indicator_of_not_mem hq, indicator_of_not_mem hq]
  exact hSame.symm ▸ hF.indicator (measurableSet_Ioo.prod MeasurableSet.univ)

theorem wilsonSpatialScale_measurable_family {S : Type*} [MeasurableSpace S]
    (k : ℕ) {r : S → ℝ} (hr : Measurable r) : Measurable (fun s ↦ aritySpatialScale (r s) k) :=
  (hr.pow_const (4 - 2 * (k : ℝ))).ennreal_ofReal

set_option maxHeartbeats 850000 in
theorem wilsonLogEndpointSource_scaledNorm_indicator_measurable (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hδ : 0 < δ) (ht : t < wilsonFullEnd ε ρ γ) (root : V) (k p : ℕ) :
    let r := wilsonLogRadius ε
    let D := wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
    Measurable ((Ioo 0 t).indicator (fun v ↦ aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (D v))) := by
  intro r D
  let U : Set (ℝ × Z) := Ioo 0 t ×ˢ univ
  let Dcut := U.indicator (uncurry D)
  have hDM : Measurable Dcut := wilsonLogEndpointSource_indicator_measurable hL W hφ hcφ hφM hB ξ hξ hVersion A hA
    hAM hMom hu huRe m hG hQ M n hn hε hγ hδ ht.le root
  have hD (v : ℝ) (hv : v ∈ Ioo 0 t) (z : Z) : Dcut (v,z) = D v z :=
    indicator_of_mem (show (v,z) ∈ U from ⟨hv, mem_univ _⟩) _
  have hD₀ (v : ℝ) (hv : v ∉ Ioo 0 t) (z : Z) : Dcut (v,z) = 0 :=
    indicator_of_not_mem (show (v,z) ∉ U from fun h ↦ hv h.1) _
  have hS (v : ℝ) (a : T) (z : Z) : Dcut (v,fun j ↦ a + z j) = Dcut (v,z) := by
    by_cases hv : v ∈ Ioo 0 t
    · rw [hD v hv, hD v hv]
      exact (wilsonLogEndpointSource_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
        hAM hMom hu huRe m hG hQ M n hn hε hγ hδ (hv.2.trans ht) root).2.1 a z
    · rw [hD₀ v hv, hD₀ v hv]
  have hrM : Measurable r := measurable_const.mul Real.measurable_exp
  let f (v : ℝ) := aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (fun z ↦ Dcut (v,z))
  have hf : Measurable f := (wilsonSpatialScale_measurable_family k hrM).mul
    (endpointAnchoredNorm_measurable_family (root,false) p hrM hDM hS)
  have hEq : (Ioo 0 t).indicator (fun v ↦ aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (D v)) =
      (Ioo 0 t).indicator f := by
    funext v
    by_cases hv : v ∈ Ioo 0 t
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      change _ = aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (fun z ↦ Dcut (v,z))
      rw [funext (hD v hv)]
    · rw [indicator_of_not_mem hv, indicator_of_not_mem hv]
  exact hEq.symm ▸ hf.indicator measurableSet_Ioo

end PAM4D
