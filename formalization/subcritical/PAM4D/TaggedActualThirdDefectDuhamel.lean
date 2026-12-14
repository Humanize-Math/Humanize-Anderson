import PAM4D.TaggedActualThirdPrincipalDuhamel
import PAM4D.TaggedThirdRemainderVolterra

/-! Exact moving-radius Duhamel equality of the actual weighted third-profile defect. -/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal Interval

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 5 → T)
local notation "WZ" => (Fin 6 → T)
local instance taggedDefectDuhamelFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

theorem taggedThirdPrincipalPhysical4_continuous (X : ℝ → Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (n : Fin 3 → Fin (M+1)) (v : ℝ) :
    Continuous (taggedThirdPrincipalPhysical4 (P := P) X M ε δ n v) := by
  have hs := taggedHeatClock_pos hε v
  unfold taggedThirdPrincipalPhysical4
  apply continuous_finset_sum
  intro j _
  let μ := taggedFreeThirdRaw4 (L := L) (taggedHeatClock ε v) j.1 j.2.1
  letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure (taggedHeatClock ε v) j.1 j.2.1
  exact continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant (mul_pos hδ hs) μ)

theorem taggedThirdPrincipalPhysicalTangent4_continuous (X : ℝ → Fin 3 → ℕ → T → T → Ω → ℂ)
    (m : Fin 3 → ℂ) (G Q : Fin 3 → ℂ[X]) (M : ℕ)
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (n : Fin 3 → Fin (M+1)) (v : ℝ) :
    Continuous (taggedThirdPrincipalPhysicalTangent4 (P := P) X m G Q M (ρ := ρ) (γ := γ) hε hδ A n v) := by
  have hs := taggedHeatClock_pos hε v
  unfold taggedThirdPrincipalPhysicalTangent4
  apply continuous_finset_sum
  intro j _
  let μ := taggedFreeThirdRaw4 (L := L) (taggedHeatClock ε v) j.1 j.2.1
  let ν := taggedFreeThirdRawDerivative4 (L := L) (taggedHeatClock ε v) j.1 j.2.1
  letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure (taggedHeatClock ε v) j.1 j.2.1
  letI : IsFiniteMeasure ν := taggedFreeThirdRawDerivative4_isFiniteMeasure hs j.1 j.2.1
  exact (continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant (mul_pos hδ hs) μ)).add
    (continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant (mul_pos hδ hs) ν))

set_option maxHeartbeats 2500000 in
/-- Subtract the actual six principal attachments from each retained
third covariance coefficient before performing the complete Wilson heat
transport. This is the causal identity for the physical defect itself. -/
theorem taggedThirdPhysicalDefect4_duhamel (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    (m : Fin 3 → ℂ) {G Q : Fin 3 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (n : Fin 3 → Fin (M+1)) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hδh : δ < 1 / 2) (hερ : ε ≤ ρ) (ht₀ : 0 < t) (ht : t < wilsonShortEnd ε ρ) :
    let e := taggedThirdCompleteEndpointOrder4
    let r := wilsonLogRadius ε
    let X (v : ℝ) := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A v
    let b := taggedThirdDaughterMovingMass4 (P := P) X M n
    let d := taggedThirdDaughterMovingTangent4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A n
    let F (v : ℝ) := wilsonEndpointRelativeProfile e
      (wilsonLogEndpointDensity (P := P) (u := 1) (by simp) (by simp) m G Q (fun _ => M) (fun v => (n v:ℕ))
        (ρ := ρ) (γ := γ) hε hδ A v)
    let D (v : ℝ) := wilsonEndpointRelativeProfile e
      (wilsonLogEndpointSource (P := P) (u := 1) (by simp) (by simp) m G Q (fun _ => M) (fun v => (n v:ℕ))
        (ρ := ρ) (γ := γ) hε hδ A v)
    let F₀ := taggedThirdPrincipalPhysical4 (P := P) X M ε δ n
    let D₀ := taggedThirdPrincipalPhysicalTangent4 (P := P) X m G Q M (ρ := ρ) (γ := γ) hε hδ A n
    ∀ C : ℝ, 0 ≤ C →
      (∀ j v, v ∈ Icc 0 t → ‖(d j v).1*(b j v).2+(b j v).1*(d j v).2‖ ≤ C) →
      ∀ x : WZ, wilsonRelativeLift (F t-F₀ t) x =
        wilsonExteriorHeatTransport (δ*(r t^2-ε^2)) (wilsonRelativeLift (F 0-F₀ 0)) x +
          ∫ v in Ioo 0 t, wilsonExteriorHeatTransport (δ*(r t^2-r v^2)) (wilsonRelativeLift (D v-D₀ v)) x := by
  intro e r X b d F D F₀ D₀ C hC hBd x
  let VZ := Fin 3×Bool → T
  let f (v : ℝ) := wilsonLogEndpointDensity (P := P) (u := 1) (by simp) (by simp) m G Q (fun _ => M) (fun v => (n v:ℕ))
    (ρ := ρ) (γ := γ) hε hδ A v
  let g (v : ℝ) := wilsonLogEndpointSource (P := P) (u := 1) (by simp) (by simp) m G Q (fun _ => M) (fun v => (n v:ℕ))
    (ρ := ρ) (γ := γ) hε hδ A v
  let a (v : ℝ) := δ*(r t^2-r v^2)
  let Y (v : ℝ) := wilsonExteriorHeatTransport (a v) (g v)
  have htF : t < wilsonFullEnd ε ρ γ := ht.trans (by unfold wilsonFullEnd; exact lt_add_of_pos_right _ (by positivity))
  have hn (i : Fin 3) : (n i:ℕ) ≤ M := Nat.le_of_lt_succ (n i).isLt
  have hF (v : ℝ) := wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
    (u := 1) (by simp) (by simp) m hG hQ (fun _ => M) (fun i => (n i:ℕ)) (ρ := ρ) (γ := γ) hε hδ (0:Fin 3) v
  have hD (v : ℝ) (hv : v ∈ Ioo 0 t) := wilsonLogEndpointSource_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ
    hVersion A hA hAM hMom (u := 1) (by simp) (by simp) m hG hQ (fun _ => M) (fun i => (n i:ℕ))
    hn hε hγ hδ (hv.2.trans htF) (0:Fin 3)
  have hYM : Measurable ((Ioo 0 t ×ˢ (univ : Set VZ)).indicator (uncurry Y)) :=
    wilsonLogEndpointTransportedSource_measurable hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
      (u := 1) (by simp) (by simp) m hG hQ (fun _ => M) (fun i => (n i:ℕ)) hn hε hγ hδ htF (0:Fin 3)
  have hYB : ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Ioo 0 t, ∀ z, ‖Y v z‖ ≤ K :=
    wilsonLogEndpointTransportedSource_bounded hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
      (u := 1) (by simp) (by simp) m hG hQ (fun _ => M) (fun i => (n i:ℕ)) hn hε hρ hγ hδ htF (0:Fin 3)
  have hFE (z : VZ) : f t z = wilsonExteriorHeatTransport (a 0) (f 0) z + ∫ v in Ioo 0 t, Y v z :=
    wilsonLogEndpointDensity_duhamel hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
      (u := 1) (by simp) (by simp) m hG hQ (fun _ => M) (fun i => (n i:ℕ)) hn hε hρ hγ hδ hερ ht₀ htF (0:Fin 3) z
  obtain ⟨hYM',hYB',hFE'⟩ := wilsonRelativeDuhamel_reindex e t a (f 0) (f t) g (hF 0).2.1 (hF t).2.1
    (fun v hv => (hD v hv).2.1) hYM hYB hFE
  let Y' (v : ℝ) := wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (D v))
  have hFI (z : WZ) : IntegrableOn (fun v => Y' v z) (Ioo 0 t) := by
    let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
    haveI : IsFiniteMeasure μ := ⟨by simp [μ,Measure.restrict_apply,Real.volume_Ioo]⟩
    obtain ⟨K,hK,hKB⟩ := hYB'
    have hMeas := hYM'.comp ((measurable_id : Measurable (id : ℝ → ℝ)).prodMk
      (measurable_const : Measurable (fun _ : ℝ => z)))
    refine (integrable_const K (μ := μ)).mono' (hMeas.aestronglyMeasurable.congr ?_) ?_
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with v hv
      exact indicator_of_mem (show (v,z) ∈ Ioo 0 t ×ˢ (univ : Set WZ) from ⟨hv,mem_univ _⟩) _
    · exact (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).mono fun v hv => hKB v hv z
  have hP := taggedThirdPrincipalPhysical4_duhamel hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom m hG hQ
    M n hε hρ hγ hδ hδh ht₀ ht C hC hBd
  have hr₀ : r 0 = ε := by simp [r,wilsonLogRadius]
  have hP' (z : WZ) : wilsonRelativeLift (F₀ t) z = wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift (F₀ 0)) z +
      ∫ v in Ioo 0 t, wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (D₀ v)) z := by
    simpa only [a,hr₀] using (hP z).2
  have h := taggedThirdRemainder4_transport_sub hε hδ ht₀ (F 0) (F₀ 0) (wilsonRelativeLift (F t))
    (wilsonRelativeLift (F₀ t)) D D₀ (wilsonEndpointRelativeProfile_continuous e (hF 0).1)
    (taggedThirdPrincipalPhysical4_continuous X M hε hδ n 0)
    (fun v hv => wilsonEndpointRelativeProfile_continuous e (hD v hv).1)
    (fun v _ => taggedThirdPrincipalPhysicalTangent4_continuous X m G Q M (ρ := ρ) (γ := γ) hε hδ A n v)
    hFI (fun z => (hP z).1) hFE' hP' x
  simpa only [r,hr₀,← Pi.sub_apply] using h

end PAM4D
