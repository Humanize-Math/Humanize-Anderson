import PAM4D.WilsonNormContinuity
import PAM4D.WilsonZeroMassProjection

/-!
# Joint continuity of complementary profiles at the actual smoothing radius
-/

open Function MeasureTheory Set
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {n : ℕ}
local notation "T" => PAMTorus L
local notation "Z" => (Fin n → T)

set_option maxHeartbeats 850000 in
theorem wilsonCompactDiagonalProfile4_joint_continuousOn :
    ContinuousOn (fun q : ℝ × Z ↦ compactDiagonalProfile4 L q.1 q.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  let U : Set (ℝ × Z) := Ioi (0 : ℝ) ×ˢ univ
  let S : Set ((ℝ × Z) × T) := U ×ˢ univ
  let G (q : (ℝ × Z) × T) := compactTorusHeat4 L q.1.1 q.2 *
    ∏ j, compactTorusHeat4 L q.1.1 (q.1.2 j - q.2)
  have hK {f : (ℝ × Z) × T → T} (hf : Continuous f) :
      ContinuousOn (fun q ↦ compactTorusHeat4 L q.1.1 (f q)) S := by
    let m (q : (ℝ × Z) × T) := (q.1.1, f q)
    have hm : Continuous m := (continuous_fst.comp continuous_fst).prodMk hf
    have hMap : MapsTo m S (Ioi (0 : ℝ) ×ˢ (univ : Set T)) := fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
    change ContinuousOn ((fun q : ℝ × T ↦ compactTorusHeat4 L q.1 q.2) ∘ m) S
    exact wilsonCompactTorusHeat4_joint_continuousOn.comp hm.continuousOn hMap
  have hC : ContinuousOn G S := (hK continuous_snd).mul (continuousOn_finset_prod _ fun j _ ↦
    hK (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).sub continuous_snd))
  change ContinuousOn (fun q : ℝ × Z ↦ ∫ a : T, G (q,a)) U
  exact continuousOn_parametric_integral_compact volume hC

set_option maxHeartbeats 650000 in
theorem wilsonRelativeZeroMass_continuousOn_family {S : Type*} [TopologicalSpace S] {U : Set S}
    {τ : S → ℝ} (hτ : ContinuousOn τ U) (hτ₀ : ∀ s ∈ U, 0 < τ s)
    {F : S × Z → ℂ} (hF : ContinuousOn F (U ×ˢ univ)) :
    ContinuousOn (fun q : S × Z ↦ wilsonRelativeZeroMass (τ q.1) (fun z ↦ F (q.1,z)) q.2) (U ×ˢ univ) := by
  let a (s : S) := ∫ z : Z, F (s,z)
  have ha : ContinuousOn a U := continuousOn_parametric_integral_compact volume hF
  have ha' : ContinuousOn (fun q : S × Z ↦ a q.1) (U ×ˢ univ) :=
    ha.comp continuous_fst.continuousOn (fun q hq ↦ hq.1)
  have hP : ContinuousOn (fun q : S × Z ↦ (compactDiagonalProfile4 L (τ q.1) q.2 : ℂ)) (U ×ˢ univ) := by
    have hτ' : ContinuousOn (fun q : S × Z ↦ τ q.1) (U ×ˢ univ) := hτ.comp continuous_fst.continuousOn (fun q hq ↦ hq.1)
    let m (q : S × Z) := (τ q.1, q.2)
    have hm : ContinuousOn m (U ×ˢ univ) := hτ'.prodMk continuous_snd.continuousOn
    have hMap : MapsTo m (U ×ˢ univ) (Ioi (0 : ℝ) ×ˢ (univ : Set Z)) := fun q hq ↦ ⟨hτ₀ q.1 hq.1, mem_univ _⟩
    have hReal : ContinuousOn ((fun q : ℝ × Z ↦ compactDiagonalProfile4 L q.1 q.2) ∘ m) (U ×ˢ univ) :=
      wilsonCompactDiagonalProfile4_joint_continuousOn.comp hm hMap
    exact Complex.continuous_ofReal.comp_continuousOn hReal
  exact hF.sub (ha'.mul hP)

theorem wilsonFiniteNormSum_real_continuousOn {S A B : Type} [TopologicalSpace S] [Fintype A] [Nonempty A]
    {U : Set S} (D : Finset B) (F : A → B → S → ℝ≥0∞)
    (hC : ∀ a b, b ∈ D → ContinuousOn (fun s ↦ (F a b s).toReal) U)
    (hN : ∀ a b, b ∈ D → ∀ s ∈ U, F a b s ≠ ⊤) :
    ContinuousOn (fun s ↦ (⨆ a, ∑ b ∈ D, F a b s).toReal) U ∧
      ∀ s ∈ U, (⨆ a, ∑ b ∈ D, F a b s) ≠ ⊤ := by
  let G (a : A) (s : S) := ∑ b ∈ D, F a b s
  have hFF (a : A) (s : S) (hs : s ∈ U) : G a s ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun b hb ↦ hN a b hb s hs)
  have hFC (a : A) : ContinuousOn (fun s ↦ (G a s).toReal) U := by
    refine (continuousOn_finset_sum D (fun b hb ↦ hC a b hb)).congr ?_
    intro s hs
    exact ENNReal.toReal_sum (fun b hb ↦ hN a b hb s hs)
  have hSup (s : S) (hs : s ∈ U) : (⨆ a, G a s).toReal = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ (G a s).toReal) := by
    rw [ENNReal.toReal_iSup (fun d ↦ hFF d s hs), Finset.sup'_univ_eq_ciSup]
  refine ⟨(ContinuousOn.finset_sup'_apply Finset.univ_nonempty (fun a _ ↦ hFC a)).congr hSup, ?_⟩
  intro s hs
  change (⨆ a, G a s) ≠ ⊤
  have hEq : (⨆ a, G a s) = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ G a s) :=
    (Finset.sup'_univ_eq_ciSup _).symm
  rw [hEq]
  obtain ⟨a, _, hEqA⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ G a s)
  rw [hEqA]
  exact hFF a s hs

end PAM4D
