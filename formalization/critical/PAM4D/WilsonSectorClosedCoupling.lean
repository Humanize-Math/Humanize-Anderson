import PAM4D.WilsonSectorDegreeTail
import PAM4D.WilsonSectorTerminalRegularity

/-!
# Joint coupling continuation on the terminal Wilson clock
-/

open Finset Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap ENNReal Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V] [Nonempty V]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 1600000 in
/-- The retained arity cap has the joint closed-clock coupling
extension used to continue the bootstrap through every coupling. -/
theorem wilsonSectorLogArityCap_rescaleCoupling_continuous_extension
    (p M k : ℕ) (root : Fin k) (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) [IsProbabilityMeasure P] {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i * u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    {ε ρ γ a₀ δ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha₀ : 0 < a₀) (hδ : 0 < δ) (hερ : ε ≤ ρ) :
    let t₁ := wilsonSectorFullEnd ε ρ γ a₀
    let Y (v t : ℝ) := wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a₀
      (fun j ↦ rescaleCoupling v (G j)) (fun j ↦ rescaleCoupling v (Q j)) M A k t
    ∃ Y₁ : ℝ → ℝ → ℝ, ContinuousOn (uncurry Y₁) ((univ : Set ℝ) ×ˢ Icc 0 t₁) ∧
      ∀ v t, t ∈ Ico 0 t₁ → Y₁ v t = (Y v t).toReal := by
  intro t₁ Y
  let Z := Fin k × Bool → T
  let N := Fin k → Fin (M + 1)
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 t₁
  let r (z : ℝ × ℝ) := wilsonLogRadius ε z.2
  have hr : ContinuousOn r S := ((continuous_const.mul Real.continuous_exp).comp continuous_snd).continuousOn
  have hr₀ (z : ℝ × ℝ) (_ : z ∈ S) : 0 < r z := wilsonLogRadius_pos hε z.2
  let F (d : Fin k → V) (n : N) := wilsonSectorLogEndpointDensity (P := P) (u ∘ d) (m ∘ d)
    (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) (fun i ↦ hm (d i)) hε hδ ρ γ a₀
    (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i:ℕ)) A
  have hn (n : N) (i : Fin k) : (n i:ℕ) ≤ M := Nat.lt_succ_iff.mp (n i).isLt
  have hF (d : Fin k → V) (n : N) : ContinuousOn (uncurry (F d n)) (Icc 0 t₁ ×ˢ univ) :=
    wilsonSectorLogEndpointDensity_continuousOn (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
      (fun i ↦ huRe (d i)) (fun i ↦ hm (d i)) hε hδ hρ hγ ha₀ (G ∘ d) (Q ∘ d) (fun _ ↦ M)
      (fun i ↦ (n i:ℕ)) (hn n) A hAM hMom
  have hFS (d : Fin k → V) (n : N) (t : ℝ) (ht : t ∈ Icc 0 t₁) (a : T) (z : Z) :
      F d n t (fun j ↦ a+z j) = F d n t z := by
    rcases lt_or_eq_of_le ht.2 with ht' | ht'
    · let b := δ*wilsonLogRadius ε t^2
      have hb : 0 < b := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
      let s := wilsonSectorHeatTime ε ρ γ a₀ t
      have hEq : F d n t = wilsonSectorCutoffWhiteEndpointCumulant (P := P) (u ∘ d) (m ∘ d)
          (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hb s (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i:ℕ)) A := by
        funext z
        rw [← wilsonSectorStochasticEndpointPath_eq_white]
        unfold F wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen wilsonSectorStochasticEndpointPath
          wilsonSectorSampleEndpointPath wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
        simp only [wilsonSectorClosedGreen,if_pos (show t < wilsonSectorFullEnd ε ρ γ a₀ from ht'),b,s]
      rw [hEq]
      exact wilsonSectorCutoffWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA
        (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hb s (fun i ↦ hG (d i)) (fun i ↦ hQ (d i))
        (fun _ ↦ M) (fun i ↦ (n i:ℕ)) root a z
    · subst t
      exact wilsonSectorLogEndpointDensity_terminal_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
        (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) (fun i ↦ hm (d i))
        hε hδ hρ hγ ha₀ hερ (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) (fun _ ↦ M)
        (fun i ↦ (n i:ℕ)) (hn n) root a z
  let c (v : ℝ) (n : N) := ∏ j, ((v ^ (n j : ℕ) : ℝ) : ℂ)
  let H (d : Fin k → V) (n : N) (z : (ℝ × ℝ) × Z) := c z.1.1 n * F d n z.1.2 z.2
  let G₀ (d : Fin k → V) (n : N) (z : ℝ × ℝ) :=
    (aritySpatialScale (r z) k).toReal * (endpointAnchoredNorm (r z) p (fun e ↦ H d n (z,e))).toReal
  have hH (d : Fin k → V) (n : N) : ContinuousOn (H d n) (S ×ˢ Set.univ) := by
    apply ContinuousOn.mul
    · exact (continuous_finset_prod _ (fun j _ ↦ Complex.continuous_ofReal.comp
        ((continuous_fst.comp continuous_fst).pow (n j : ℕ)))).continuousOn
    · let f (z : (ℝ × ℝ) × Z) := (z.1.2, z.2)
      have hf : Continuous f := (continuous_snd.comp continuous_fst).prodMk continuous_snd
      have hMap : MapsTo f (S ×ˢ Set.univ) (Icc 0 t₁ ×ˢ Set.univ) := fun z hz ↦ ⟨hz.1.2, mem_univ _⟩
      show ContinuousOn (uncurry (F d n) ∘ f) (S ×ˢ Set.univ)
      exact (hF d n).comp (hf.continuousOn (s := S ×ˢ Set.univ)) hMap
  have hHS (d : Fin k → V) (n : N) (z : ℝ × ℝ) (hz : z ∈ S) (x : T) (e : Z) :
      H d n (z,fun j ↦ x + e j) = H d n (z,e) :=
    congrArg (c z.1 n * ·) (hFS d n z.2 hz.2 x e)
  have hNorm (d : Fin k → V) (n : N) :=
    endpointAnchoredNorm_toReal_continuousOn (root,false) p hr hr₀ (hH d n) (hHS d n)
  let H₀ (d : Fin k → V) (z : ℝ × ℝ) := ∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M, G₀ d n z
  let Y₁ (v t : ℝ) := Finset.univ.sup' Finset.univ_nonempty (fun d ↦ H₀ d (v,t))
  have hCont (d : Fin k → V) : ContinuousOn (H₀ d) S :=
    continuousOn_finset_sum _ (fun n _ ↦ (aritySpatialScale_toReal_continuousOn hr hr₀ k).mul (hNorm d n).1)
  refine ⟨Y₁, ContinuousOn.finset_sup'_apply Finset.univ_nonempty (fun d _ ↦ hCont d), ?_⟩
  intro v t ht
  let U := wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a₀
    (fun j ↦ rescaleCoupling v (G j)) (fun j ↦ rescaleCoupling v (Q j)) M A t
  have hUS (d : Fin k → V) (n : N) :
      wilsonSlotEndpointFamily (P := P) U d (fun j ↦ (n j : ℕ)) = fun e ↦ H d n ((v,t),e) := by
    funext e
    let X (j : Fin k) (ω : Ω) :=
      wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a₀ G Q M A t
        (d j) (n j) (e (j,false)) (e (j,true)) ω
    have hX (j : Fin k) (ω : Ω) : U (d j) (n j) (e (j,false)) (e (j,true)) ω =
        ((v ^ (n j : ℕ) : ℝ) : ℂ) * X j ω := by
      dsimp only [U, X]
      rw [wilsonSectorLogSampleVertex_rescaleCoupling, Complex.real_smul]
    have he : (fun j ↦ U (d j) (n j) (e (j,false)) (e (j,true))) =
        fun j ω ↦ ((v ^ (n j : ℕ) : ℝ) : ℂ) * X j ω := funext fun j ↦ funext (hX j)
    unfold wilsonSlotEndpointFamily wilsonEndpointFamily
    rw [he, uvOrderedCumulant_mul_slots (P := P)]
    change (∏ j, ((v ^ (n j : ℕ) : ℝ) : ℂ)) * uvOrderedCumulant P X = H d n ((v,t),e)
    rfl
  let f (d : Fin k → V) (n : N) :=
    wilsonSlotEndpointNorm (P := P) (r (v,t)) p U d (fun j ↦ (n j : ℕ))
  have hEq (d : Fin k → V) (n : N) : (f d n).toReal = G₀ d n (v,t) := by
    simp only [f, G₀, wilsonSlotEndpointNorm, Fintype.card_fin, hUS, ENNReal.toReal_mul]
    rfl
  have hFin (d : Fin k → V) (n : N) : f d n ≠ ⊤ := by
    simp only [f, wilsonSlotEndpointNorm, Fintype.card_fin, hUS]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hNorm d n).2 (v,t) ⟨mem_univ _, ht.1, ht.2.le⟩)
  change Y₁ v t = (⨆ d, ∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M, f d n).toReal
  rw [ENNReal.toReal_iSup (fun d ↦ ENNReal.sum_ne_top.mpr (fun n _ ↦ hFin d n)),
    ← Finset.sup'_univ_eq_ciSup]
  simp only [Y₁, H₀, ENNReal.toReal_sum (fun n _ ↦ hFin _ n), hEq]
  rfl

theorem wilsonSectorLogArityCap_rescaleCoupling_zero [IsProbabilityMeasure P]
    (p M k : ℕ) (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    {ε ρ γ a₀ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T, ℂ)) (t : ℝ) :
    wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a₀ (fun j ↦ rescaleCoupling 0 (G j))
      (fun j ↦ rescaleCoupling 0 (Q j)) M A k t = 0 := by
  cases k with
  | zero => exact wilsonSectorLogArityCap_zero p u m hu huRe hm hε hδ ρ γ a₀ _ _ M A t
  | succ k =>
    have hG₀ (i : V) : rescaleCoupling 0 (G i) = 0 :=
      rescaleCoupling_zero_of_const_zero (hG i 0 (by decide))
    have hQ₀ (i : V) : rescaleCoupling 0 (Q i) = 0 :=
      rescaleCoupling_zero_of_const_zero (hQ i 0 (by decide))
    have hX (i : V) (n : ℕ) (x y : T) (ω : Ω) :
        wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a₀ (fun j ↦ rescaleCoupling 0 (G j))
          (fun j ↦ rescaleCoupling 0 (Q j)) M A t i n x y ω = 0 := by
      simp [wilsonSectorLogSampleVertex, hG₀, hQ₀,
        uvBoundedPotential, finiteVertex_eq_sum]
    have hZero : uvOrderedCumulant P (fun (_ : Fin (k+1)) (_ : Ω) ↦ 0) = 0 := by
      simpa using uvOrderedCumulant_mul_slots (P := P) (fun _ : Fin (k+1) ↦ (0 : ℂ))
        (fun _ (_ : Ω) ↦ (1 : ℂ))
    let X := wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a₀ (fun j ↦ rescaleCoupling 0 (G j))
      (fun j ↦ rescaleCoupling 0 (Q j)) M A t
    have hZ (d : Fin (k+1) → V) (n : Fin (k+1) → ℕ) :
        wilsonSlotEndpointFamily (P := P) X d n = 0 := by
      funext z
      unfold wilsonSlotEndpointFamily wilsonEndpointFamily
      have hSlots : (fun i ω ↦ X (d i) (n i) (z (i,false)) (z (i,true)) ω) =
          fun (_ : Fin (k+1)) (_ : Ω) ↦ 0 := funext fun _ ↦ funext fun _ ↦ hX _ _ _ _ _
      exact (congrArg (uvOrderedCumulant P) hSlots).trans hZero
    change wilsonFiniteArityNorm (P := P) (wilsonLogRadius ε t) p M X (k+1) = 0
    simp [wilsonFiniteArityNorm, wilsonSlotEndpointNorm, hZ, endpointAnchoredNorm, endpointAnchoredSlice]

end PAM4D
