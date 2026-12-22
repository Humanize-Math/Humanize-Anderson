import Mathlib.MeasureTheory.Integral.Prod

/-!
# The two cross pairings in the short-scale third moment

Permuting the middle coordinates turns each crossing into a tensor
product of two integrable kernels. Integrating out the first pair then
gives the two copies of the contracted function, in either order.
The covariance kernel only needs to be integrable on the product.
-/
noncomputable section
namespace Critical.ShortTest
open MeasureTheory

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
  {A B : E → ℝ} {F C : E × E → ℝ} {L M : ℝ}

private theorem id_preserving {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    MeasurePreserving (id : X → X) μ μ := ⟨measurable_id,Measure.map_id⟩

/-- Interchange coordinates two and three on four copies of the same
measure space, using association and the ordinary swap on two copies. -/
private theorem middle (ν : Measure E) [IsFiniteMeasure ν] :
    MeasurePreserving (fun t : (E × E) × (E × E) => ((t.1.1,t.2.1),(t.1.2,t.2.2)))
      ((ν.prod ν).prod (ν.prod ν)) ((ν.prod ν).prod (ν.prod ν)) := by
  have hs : MeasurePreserving Prod.swap (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  have h₃ := measurePreserving_prodAssoc ν ν ν
  have h₄ := measurePreserving_prodAssoc ν ν (ν.prod ν)
  have h := h₃.comp ((hs.prod (id_preserving ν)).comp (MeasurePreserving.symm _ h₃))
  exact (MeasurePreserving.symm _ h₄).comp (((id_preserving ν).prod h).comp h₄)

private theorem cross_integrable {σ : E × E → E × E}
    (hs : MeasurePreserving σ (ν.prod ν) (ν.prod ν)) (hc : Integrable C (ν.prod ν)) :
    Integrable (fun t : (E × E) × (E × E) =>
      C (t.1.1,(σ t.2).1) * C (t.1.2,(σ t.2).2)) ((ν.prod ν).prod (ν.prod ν)) := by
  have hp := (middle ν).comp ((id_preserving (ν.prod ν)).prod hs)
  have hi := hc.mul_prod hc
  rw [← hp.map_eq] at hi
  exact hi.comp_measurable hp.measurable

theorem pair_direct_integrable (hc : Integrable C (ν.prod ν)) :
    Integrable (fun t : (E × E) × (E × E) =>
      C (t.1.1,t.2.1) * C (t.1.2,t.2.2)) ((ν.prod ν).prod (ν.prod ν)) :=
  cross_integrable (id_preserving (ν.prod ν)) hc

theorem pair_exchange_integrable (hc : Integrable C (ν.prod ν)) :
    Integrable (fun t : (E × E) × (E × E) =>
      C (t.1.1,t.2.2) * C (t.1.2,t.2.1)) ((ν.prod ν).prod (ν.prod ν)) :=
  cross_integrable Measure.measurePreserving_swap hc

private theorem pairing {σ : E × E → E × E}
    (hs : MeasurePreserving σ (ν.prod ν) (ν.prod ν))
    (hp : ∀ p, B (σ p).1 * B (σ p).2 = B p.1 * B p.2)
    (ha : Measurable A) (hf : Measurable F) (ba : ∀ x, |A x| ≤ L) (bf : ∀ p, |F p| ≤ M)
    (hc : Integrable C (ν.prod ν)) (hb : ∀ᵐ y ∂ν, B y = ∫ x, A x * C (x,y) ∂ν) :
    Integrable (fun p => F p * (B p.1 * B p.2)) (ν.prod ν) ∧
    Integrable (fun t : (E × E) × (E × E) =>
      ((A t.1.1 * A t.1.2) * F t.2) * (C (t.1.1,(σ t.2).1) * C (t.1.2,(σ t.2).2)))
        ((ν.prod ν).prod (ν.prod ν)) ∧
    (∫ p, F p * (B p.1 * B p.2) ∂ν.prod ν) =
      ∫ t : (E × E) × (E × E), ((A t.1.1 * A t.1.2) * F t.2) *
        (C (t.1.1,(σ t.2).1) * C (t.1.2,(σ t.2).2)) ∂(ν.prod ν).prod (ν.prod ν) := by
  let μ := ν.prod ν
  let W (t : (E × E) × (E × E)) :=
    ((A t.1.1 * A t.1.2) * F t.2) * (C (t.1.1,(σ t.2).1) * C (t.1.2,(σ t.2).2))
  have hm : Measurable (fun t : (E × E) × (E × E) => (A t.1.1 * A t.1.2) * F t.2) :=
    ((ha.comp (measurable_fst.comp measurable_fst)).mul
      (ha.comp (measurable_snd.comp measurable_fst))).mul (hf.comp measurable_snd)
  have hi : Integrable W (μ.prod μ) := by
    refine (cross_integrable hs hc).bdd_mul hm.aestronglyMeasurable ⟨L*L*M,fun t => ?_⟩
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    have hL : 0 ≤ L := (abs_nonneg _).trans (ba t.1.1)
    exact mul_le_mul (mul_le_mul (ba _) (ba _) (abs_nonneg _) hL) (bf _)
      (abs_nonneg _) (mul_nonneg hL hL)
  have h₁ : ∀ᵐ p ∂μ, B p.1 = ∫ x, A x * C (x,p.1) ∂ν :=
    Measure.quasiMeasurePreserving_fst.ae hb
  have h₂ : ∀ᵐ p ∂μ, B p.2 = ∫ x, A x * C (x,p.2) ∂ν :=
    Measure.quasiMeasurePreserving_snd.ae hb
  have he : (fun p => F p * (B p.1 * B p.2)) =ᵐ[μ] fun p => ∫ q, W (q,p) ∂μ := by
    filter_upwards [hs.quasiMeasurePreserving.ae h₁,hs.quasiMeasurePreserving.ae h₂] with p hu hv
    rw [← hp p,hu,hv,← integral_prod_mul (μ := ν) (ν := ν),← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    dsimp only [W]
    ac_rfl
  exact ⟨hi.integral_prod_right.congr he.symm,hi,
    (integral_congr_ae he).trans (integral_prod_symm W hi).symm⟩

theorem pair_direct (ha : Measurable A) (hf : Measurable F)
    (ba : ∀ x, |A x| ≤ L) (bf : ∀ p, |F p| ≤ M)
    (hc : Integrable C (ν.prod ν)) (hb : ∀ᵐ y ∂ν, B y = ∫ x, A x * C (x,y) ∂ν) :
    Integrable (fun p => F p * (B p.1 * B p.2)) (ν.prod ν) ∧
    Integrable (fun t : (E × E) × (E × E) =>
      ((A t.1.1 * A t.1.2) * F t.2) * (C (t.1.1,t.2.1) * C (t.1.2,t.2.2)))
        ((ν.prod ν).prod (ν.prod ν)) ∧
    (∫ p, F p * (B p.1 * B p.2) ∂ν.prod ν) =
      ∫ t : (E × E) × (E × E), ((A t.1.1 * A t.1.2) * F t.2) *
        (C (t.1.1,t.2.1) * C (t.1.2,t.2.2)) ∂(ν.prod ν).prod (ν.prod ν) :=
  pairing (id_preserving (ν.prod ν)) (B := B) (fun _ => rfl) ha hf ba bf hc hb

theorem pair_exchange (ha : Measurable A) (hf : Measurable F)
    (ba : ∀ x, |A x| ≤ L) (bf : ∀ p, |F p| ≤ M)
    (hc : Integrable C (ν.prod ν)) (hb : ∀ᵐ y ∂ν, B y = ∫ x, A x * C (x,y) ∂ν) :
    Integrable (fun p => F p * (B p.1 * B p.2)) (ν.prod ν) ∧
    Integrable (fun t : (E × E) × (E × E) =>
      ((A t.1.1 * A t.1.2) * F t.2) * (C (t.1.1,t.2.2) * C (t.1.2,t.2.1)))
        ((ν.prod ν).prod (ν.prod ν)) ∧
    (∫ p, F p * (B p.1 * B p.2) ∂ν.prod ν) =
      ∫ t : (E × E) × (E × E), ((A t.1.1 * A t.1.2) * F t.2) *
        (C (t.1.1,t.2.2) * C (t.1.2,t.2.1)) ∂(ν.prod ν).prod (ν.prod ν) :=
  pairing Measure.measurePreserving_swap (B := B) (fun _ => mul_comm _ _) ha hf ba bf hc hb

end Critical.ShortTest
