import PAM4D.WilsonMovingDensityContinuity
import PAM4D.WilsonFiniteArityNorm

/-!
# Continuity of the finite physical arity norm along a compact clock interval
-/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem wilsonExteriorDiameter_continuous (n : ℕ) :
    Continuous (fun z : Fin n → T ↦ uvVertexDiameter (Fin.cons 0 z)) := by
  have h : Continuous (fun z : Fin n → T ↦ uvScaledExteriorWeight 1 1 z - 1) :=
    (uvScaledExteriorWeight_continuous (n := n) 1 1 L).sub continuous_const
  simpa only [uvScaledExteriorWeight, pow_one, div_one, add_sub_cancel_left] using h

set_option maxHeartbeats 850000 in
theorem endpointAnchoredNorm_toReal_continuousOn {S I : Type*} [TopologicalSpace S] [Fintype I]
    (i : I) (p : ℕ) {U : Set S} {r : S → ℝ} (hr : ContinuousOn r U) (hr₀ : ∀ s ∈ U, 0 < r s)
    {F : S × (I → T) → ℂ} (hF : ContinuousOn F (U ×ˢ univ))
    (hFS : ∀ s ∈ U, ∀ b z, F (s, (fun j ↦ b + z j)) = F (s,z)) :
    ContinuousOn (fun s ↦ (endpointAnchoredNorm (r s) p (fun z ↦ F (s,z))).toReal) U ∧
    (∀ s ∈ U, endpointAnchoredNorm (r s) p (fun z ↦ F (s,z)) ≠ ⊤) := by
  let n := Fintype.card (OtherEndpoint i)
  let e : Fin n ≃ OtherEndpoint i := (Fintype.equivFin (OtherEndpoint i)).symm
  let Z := Fin n → T
  let Y (q : S × Z) := orderedAnchoredProfile (fun z ↦ F (q.1,z)) i e q.2
  have hMap : Continuous (fun z : Z ↦ ((0 : T), fun j : OtherEndpoint i ↦ z (e.symm j))) :=
    continuous_const.prodMk (continuous_pi (fun j ↦ continuous_apply (e.symm j)))
  have hEmbed : Continuous (fun z : Z ↦ fillEndpoint i 0 (fun j ↦ z (e.symm j))) :=
    (continuous_fillEndpoint i).comp hMap
  have hY : ContinuousOn Y (U ×ˢ univ) := hF.comp
    (continuous_fst.prodMk (hEmbed.comp continuous_snd)).continuousOn (fun q hq ↦ ⟨hq.1, mem_univ _⟩)
  let w (q : S × Z) := uvScaledExteriorWeight (r q.1) p q.2
  have hw : ContinuousOn w (U ×ˢ univ) := by
    have hD : Continuous (fun q : S × Z ↦ uvVertexDiameter (Fin.cons 0 q.2)) :=
      (wilsonExteriorDiameter_continuous n).comp continuous_snd
    have hr' : ContinuousOn (fun q : S × Z ↦ r q.1) (U ×ˢ univ) :=
      hr.comp continuous_fst.continuousOn (fun _ q ↦ q.1)
    exact (continuousOn_const.add (hD.continuousOn.div hr' (fun q hq ↦ (hr₀ q.1 hq.1).ne'))).pow p
  let J (s : S) := ∫ z : Z, w (s,z) * ‖Y (s,z)‖
  have hJ : ContinuousOn J U := continuousOn_parametric_integral_compact volume (hw.mul hY.norm)
  have hEq (s : S) (hs : s ∈ U) : endpointAnchoredNorm (r s) p (fun z ↦ F (s,z)) = ENNReal.ofReal (J s) := by
    have hC : Continuous (fun z : I → T ↦ F (s,z)) :=
      continuous_iff_continuousOn_univ.mpr (hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z _ ↦ ⟨hs, mem_univ z⟩))
    exact endpointAnchoredNorm_eq_uvWeightedL1_of_continuous (hr₀ s hs) p _ hC.measurable hC (hFS s hs) i e
  refine ⟨hJ.congr ?_, fun s hs ↦ hEq s hs ▸ ?_⟩
  · intro s hs
    change (endpointAnchoredNorm (r s) p (fun z ↦ F (s,z))).toReal = J s
    rw [hEq s hs, ENNReal.toReal_ofReal]
    exact integral_nonneg (fun z ↦ mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le (hr₀ s hs) p z)) (norm_nonneg _))
  · exact ENNReal.ofReal_ne_top

theorem aritySpatialScale_toReal_continuousOn {S : Type*} [TopologicalSpace S] {U : Set S}
    {r : S → ℝ} (hr : ContinuousOn r U) (hr₀ : ∀ s ∈ U, 0 < r s) (k : ℕ) :
    ContinuousOn (fun s ↦ (aritySpatialScale (r s) k).toReal) U := by
  refine (hr.rpow_const (p := 4 - 2 * (k : ℝ)) (fun s hs ↦ Or.inl (hr₀ s hs).ne')).congr ?_
  intro s hs
  unfold aritySpatialScale
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (hr₀ s hs).le _)

set_option maxHeartbeats 850000 in
theorem wilsonFiniteArityNorm_real_continuousOn {Ω A S : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype A] [Nonempty A] [TopologicalSpace S] {U : Set S}
    {r : S → ℝ} (hr : ContinuousOn r U) (hr₀ : ∀ s ∈ U, 0 < r s) (p M k : ℕ) (root : Fin k)
    (X : S → A → ℕ → T → T → Ω → ℂ)
    (hC : ∀ (d : Fin k → A) (n : Fin k → Fin (M + 1)),
      ContinuousOn (fun q : S × (Fin k × Bool → T) ↦
        wilsonSlotEndpointFamily (P := P) (X q.1) d (fun v ↦ (n v : ℕ)) q.2) (U ×ˢ univ))
    (hS : ∀ s ∈ U, ∀ (d : Fin k → A) (n : Fin k → Fin (M + 1)),
      let F := wilsonSlotEndpointFamily (P := P) (X s) d (fun v ↦ (n v : ℕ))
      ∀ a z, F (fun j ↦ a + z j) = F z) :
    ContinuousOn (fun s ↦ (wilsonFiniteArityNorm (P := P) (r s) p M (X s) k).toReal) U ∧
      ∀ s ∈ U, wilsonFiniteArityNorm (P := P) (r s) p M (X s) k ≠ ⊤ := by
  let S₀ := wilsonRetainedSlotDegrees (Fin k) M
  let f (d : Fin k → A) (n : Fin k → Fin (M + 1)) (s : S) :=
    wilsonSlotEndpointNorm (P := P) (r s) p (X s) d (fun v ↦ (n v : ℕ))
  have hF (d : Fin k → A) (n : Fin k → Fin (M + 1)) :
      ContinuousOn (fun s ↦ (f d n s).toReal) U ∧ (∀ s ∈ U, f d n s ≠ ⊤) := by
    obtain ⟨hFC, hFF⟩ := endpointAnchoredNorm_toReal_continuousOn (root,false) p hr hr₀ (hC d n)
      (fun s hs ↦ hS s hs d n)
    constructor
    · simpa only [f, wilsonSlotEndpointNorm, ENNReal.toReal_mul] using
        (aritySpatialScale_toReal_continuousOn hr hr₀ (Fintype.card (Fin k))).mul hFC
    · exact fun s hs ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFF s hs)
  let F (d : Fin k → A) (s : S) := ∑ n ∈ S₀, f d n s
  have hFF (d : Fin k → A) (s : S) (hs : s ∈ U) : F d s ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun n _ ↦ (hF d n).2 s hs)
  have hFC (d : Fin k → A) : ContinuousOn (fun s ↦ (F d s).toReal) U := by
    refine (continuousOn_finset_sum S₀ (fun n _ ↦ (hF d n).1)).congr ?_
    intro s hs
    exact ENNReal.toReal_sum (fun n _ ↦ (hF d n).2 s hs)
  have hSup (s : S) (hs : s ∈ U) : (wilsonFiniteArityNorm (P := P) (r s) p M (X s) k).toReal =
      Finset.univ.sup' Finset.univ_nonempty (fun d ↦ (F d s).toReal) := by
    change (⨆ d, F d s).toReal = _
    rw [ENNReal.toReal_iSup (fun d ↦ hFF d s hs), Finset.sup'_univ_eq_ciSup]
  refine ⟨(ContinuousOn.finset_sup'_apply Finset.univ_nonempty (fun d _ ↦ hFC d)).congr hSup, ?_⟩
  intro s hs
  change (⨆ d, F d s) ≠ ⊤
  have hEq : (⨆ d, F d s) = Finset.univ.sup' Finset.univ_nonempty (fun d ↦ F d s) :=
    (Finset.sup'_univ_eq_ciSup _).symm
  rw [hEq]
  obtain ⟨d, _, hEqD⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun d ↦ F d s)
  rw [hEqD]
  exact hFF d s hs

end PAM4D
