import PAM4D.WilsonLogProjectedCap
import PAM4D.WilsonSectorArityCap
import PAM4D.WilsonMeanProjectionSource

/-!
# Actual closed mixed-sector cap for the low complementary profiles
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonSectorLogProjectedProfile (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re) (G Q : V → ℂ[X]) (M : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a₀ : ℝ)
    (A : Ω → C(T, ℂ)) {k : ℕ} (hk : 0 < k) (v : ℝ) (d : Fin k → V) (n : Fin k → Fin (M + 1)) :
    (Fin (2 * k - 1) → T) → ℂ :=
  wilsonRelativeZeroMass (δ * wilsonLogRadius ε v ^ 2) (wilsonEndpointRelativeProfile (wilsonCanonicalEndpointOrder k hk)
    (wilsonSectorLogEndpointDensity (P := P) (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i))
      (fun i ↦ hm (d i)) hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun j ↦ (n j : ℕ)) A v))

def wilsonSectorLogProjectedCap (p : ℕ) (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re) (G Q : V → ℂ[X]) (M : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a₀ : ℝ)
    (A : Ω → C(T, ℂ)) {k : ℕ} (hk : 0 < k) (v : ℝ) : ℝ≥0∞ :=
  ⨆ d : Fin k → V, ∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M,
    aritySpatialScale (wilsonLogRadius ε v) k * endpointAnchoredNorm (wilsonLogRadius ε v) p
      (wilsonRelativeLift (wilsonSectorLogProjectedProfile (P := P) u m hu huRe hm G Q M hε hδ ρ γ a₀ A hk v d n))

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogProjectedCap_real_regular [Fintype V] [Nonempty V] (p M : ℕ) {k : ℕ} (hk : 0 < k) (A : Ω → C(T,ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    (G Q : V → ℂ[X])
    {ε ρ γ a₀ δ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha₀ : 0 < a₀) (hδ : 0 < δ) :
    let t := wilsonSectorFullEnd ε ρ γ a₀
    let Y := wilsonSectorLogProjectedCap (P := P) p u m hu huRe hm G Q M hε hδ ρ γ a₀ A hk
    ContinuousOn (fun v ↦ (Y v).toReal) (Icc 0 t) ∧ ∀ v ∈ Icc 0 t, Y v ≠ ⊤ := by
  intro t Y
  let r := wilsonLogRadius ε
  let θ (v : ℝ) := δ * r v ^ 2
  let e := wilsonCanonicalEndpointOrder k hk
  let I := Fin ((2 * k - 1) + 1)
  let Z := Fin (2 * k - 1) → T
  have hr : Continuous r := continuous_const.mul Real.continuous_exp
  have hr₀ (s : ℝ) (_ : s ∈ Icc 0 t) : 0 < r s := wilsonLogRadius_pos hε s
  have hθ : Continuous θ := continuous_const.mul (hr.pow 2)
  let g (d : Fin k → V) (n : Fin k → Fin (M + 1)) (v : ℝ) :=
    wilsonSectorLogProjectedProfile (P := P) u m hu huRe hm G Q M hε hδ ρ γ a₀ A hk v d n
  let x (d : Fin k → V) (n : Fin k → Fin (M + 1)) (v : ℝ) :=
    aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (wilsonRelativeLift (g d n v))
  have hPair (d : Fin k → V) (n : Fin k → Fin (M + 1)) :
      ContinuousOn (fun v ↦ (x d n v).toReal) (Icc 0 t) ∧ ∀ v ∈ Icc 0 t, x d n v ≠ ⊤ := by
    let f := wilsonSectorLogEndpointDensity (P := P) (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i))
      (fun i ↦ hm (d i)) hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun j ↦ (n j : ℕ)) A
    have hf : ContinuousOn (uncurry f) (Icc 0 t ×ˢ univ) :=
      wilsonSectorLogEndpointDensity_continuousOn (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i))
        (fun i ↦ hm (d i)) hε hδ hρ hγ ha₀ (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun v ↦ (n v : ℕ))
        (fun i ↦ Nat.lt_succ_iff.mp (n i).isLt) A hAM hMom
    let ed (z : Z) := (Fin.cons (α := fun _ : I ↦ T) 0 z) ∘ e.symm
    have he : Continuous ed :=
      (continuous_pi (fun i ↦ continuous_apply (e.symm i))).comp wilsonRelativeAnchor_continuous
    let e₀ (q : ℝ × Z) := (q.1, ed q.2)
    have he₀ : Continuous e₀ := continuous_fst.prodMk (he.comp continuous_snd)
    have heMap : MapsTo e₀ (Icc 0 t ×ˢ (univ : Set Z)) (Icc 0 t ×ˢ (univ : Set (Fin k × Bool → T))) :=
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have hf' : ContinuousOn ((uncurry f) ∘ e₀) (Icc 0 t ×ˢ univ) := hf.comp he₀.continuousOn heMap
    have hg : ContinuousOn (uncurry (g d n)) (Icc 0 t ×ˢ univ) :=
      wilsonRelativeZeroMass_continuousOn_family hθ.continuousOn (fun v hv ↦ mul_pos hδ (pow_pos (hr₀ v hv) 2)) hf'
    let shift (z : I → T) (j : Fin (2 * k - 1)) := z j.succ - z 0
    have hShift : Continuous shift := continuous_pi fun j ↦ (continuous_apply j.succ).sub (continuous_apply 0)
    let e₁ (q : ℝ × (I → T)) := (q.1, shift q.2)
    have he₁ : Continuous e₁ := continuous_fst.prodMk (hShift.comp continuous_snd)
    have heMap' : MapsTo e₁ (Icc 0 t ×ˢ (univ : Set (I → T))) (Icc 0 t ×ˢ (univ : Set Z)) :=
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have hgComp : ContinuousOn ((uncurry (g d n)) ∘ e₁) (Icc 0 t ×ˢ univ) :=
      hg.comp he₁.continuousOn heMap'
    have hg' : ContinuousOn (fun q : ℝ × (I → T) ↦ wilsonRelativeLift (g d n q.1) q.2) (Icc 0 t ×ˢ univ) := by
      apply hgComp.congr
      intro q _
      rfl
    obtain ⟨hC, hN⟩ := endpointAnchoredNorm_toReal_continuousOn (0 : I) p hr.continuousOn hr₀ hg'
      (fun v _ ↦ wilsonRelativeLift_stationary (g d n v))
    refine ⟨?_, fun v hv ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hN v hv)⟩
    simpa only [x, ENNReal.toReal_mul] using (aritySpatialScale_toReal_continuousOn hr.continuousOn hr₀ k).mul hC
  exact wilsonFiniteNormSum_real_continuousOn (wilsonRetainedSlotDegrees (Fin k) M) x
    (fun d n _ ↦ (hPair d n).1) (fun d n _ ↦ (hPair d n).2)

end PAM4D
