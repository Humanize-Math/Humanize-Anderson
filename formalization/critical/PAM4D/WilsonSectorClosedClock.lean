import PAM4D.WilsonSectorClock
import PAM4D.WilsonClosedClock

/-!
# Terminally closed sector Wilson trajectories
-/

open Filter MeasureTheory Set
open scoped ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T, ℂ) →L[ℂ] C(T, ℂ)

theorem wilsonSectorHeatTime_pos {ε ρ γ a t : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (ha : 0 < a)
    (ht : t < wilsonSectorFullEnd ε ρ γ a) : 0 < wilsonSectorHeatTime ε ρ γ a t :=
  mul_pos (inv_pos.mpr ha)
    (wilsonHeatTime_pos (mul_pos (Real.sqrt_pos.mpr ha) hε) (div_pos hγ ha) ht)

theorem wilsonSectorHeatTime_continuousOn_compact {ε ρ γ a b : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a)
    (hb : b < wilsonSectorFullEnd ε ρ γ a) :
    ContinuousOn (wilsonSectorHeatTime ε ρ γ a) (Icc 0 b) :=
  continuousOn_const.mul (wilsonHeatTime_continuousOn_compact
    (mul_pos (Real.sqrt_pos.mpr ha) hε) (mul_pos (Real.sqrt_pos.mpr ha) hρ) (div_pos hγ ha) hb)

def wilsonSectorClosedGreen {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hm : 0 < (m*u).re)
    (ε ρ γ a t : ℝ) : Op :=
  if t < wilsonSectorFullEnd ε ρ γ a then
    angledConvolutionPath4 L hu huRe m (wilsonSectorHeatTime ε ρ γ a t)
  else angledConvolutionResolvent4 L hu huRe m hm

set_option maxHeartbeats 650000 in
theorem wilsonSectorClosedGreen_continuousOn {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (hm : 0 < (m*u).re) {ε ρ γ a : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) :
    ContinuousOn (wilsonSectorClosedGreen (L := L) hu huRe hm ε ρ γ a)
      (Icc 0 (wilsonSectorFullEnd ε ρ γ a)) := by
  let t₁ := wilsonSectorFullEnd ε ρ γ a
  let K := wilsonSectorClosedGreen (L := L) hu huRe hm ε ρ γ a
  intro t ht
  by_cases ht₁ : t < t₁
  · let t₂ := (t+t₁)/2
    have ht₂ : t < t₂ := by dsimp [t₂]; linarith
    have ht₂₁ : t₂ < t₁ := by dsimp [t₂]; linarith
    have hc : ContinuousOn (fun s : ℝ ↦ angledConvolutionPath4 L hu huRe m (wilsonSectorHeatTime ε ρ γ a s))
        (Icc 0 t₂) := by
      intro s hs
      let S := wilsonSectorHeatTime ε ρ γ a s
      have hD := angledConvolutionPath4_hasDerivAt L hu huRe m (s := S)
        (wilsonSectorHeatTime_pos hε hγ ha (hs.2.trans_lt ht₂₁))
      have h : ContinuousAt (angledConvolutionPath4 L hu huRe m) S :=
        @HasDerivAt.continuousAt ℝ _ Op _ _ (angledConvolutionPath4 L hu huRe m)
          (angledConvolutionConnector4 L hu huRe m S) S hD
      change ContinuousWithinAt (angledConvolutionPath4 L hu huRe m ∘ wilsonSectorHeatTime ε ρ γ a) (Icc 0 t₂) s
      exact h.comp_continuousWithinAt (f := wilsonSectorHeatTime ε ρ γ a)
        (wilsonSectorHeatTime_continuousOn_compact hε hρ hγ ha ht₂₁ s hs)
    have hCont : ContinuousWithinAt K (Icc 0 t₂) t :=
      (hc.congr fun s hs ↦ if_pos (hs.2.trans_lt ht₂₁)) t ⟨ht.1,ht₂.le⟩
    have hNear : Icc 0 t₂ ∈ 𝓝[Icc 0 t₁] t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₂)] with s h₁ h₂
      exact ⟨h₁.1,h₂.le⟩
    exact hCont.mono_of_mem_nhdsWithin hNear
  · have hEq : t = t₁ := le_antisymm ht.2 (le_of_not_gt ht₁)
    subst t
    have hLim := angledConvolutionPath4_wilsonSector_terminal L hu huRe m hm ε ρ γ hγ ha
    have hNear : (fun s ↦ angledConvolutionPath4 L hu huRe m (wilsonSectorHeatTime ε ρ γ a s))
        =ᶠ[𝓝[<] t₁] K := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (if_pos hs).symm
    have hLeft : Tendsto K (𝓝[<] t₁) (𝓝 (K t₁)) := by
      rw [show K t₁ = angledConvolutionResolvent4 L hu huRe m hm from if_neg (lt_irrefl _)]
      exact hLim.congr' hNear
    have hIic : ContinuousWithinAt K (Iic t₁) t₁ := by
      rw [ContinuousWithinAt, ← Iio_union_right, nhdsWithin_union]
      exact tendsto_sup.2 ⟨hLeft, by simp only [nhdsWithin_singleton]; exact tendsto_pure_nhds _ _⟩
    exact hIic.mono inter_subset_right

set_option maxHeartbeats 1500000 in
theorem wilsonSectorClosedGreen_hasDerivAt {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (hm : 0 < (m*u).re) {ε ρ γ a t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a)
    (ht : t < wilsonSectorFullEnd ε ρ γ a) (hCorner : t ≠ wilsonShortEnd ε ρ) :
    let s := wilsonSectorHeatTime ε ρ γ a t
    HasDerivAt (wilsonSectorClosedGreen (L := L) hu huRe hm ε ρ γ a)
      (wilsonSectorJacobian ρ γ a s • angledConvolutionConnector4 L hu huRe m s) t := by
  intro s
  have hD := angledConvolutionPath4_hasDerivAt L hu huRe m (s := s) (wilsonSectorHeatTime_pos hε hγ ha ht)
  have hD' : HasDerivAt (angledConvolutionPath4 L hu huRe m ∘ wilsonSectorHeatTime ε ρ γ a)
      (wilsonSectorJacobian ρ γ a s • angledConvolutionConnector4 L hu huRe m s) t :=
    HasDerivAt.scomp (F := Op) (𝕜' := ℝ) (g₁ := angledConvolutionPath4 L hu huRe m)
      t hD (wilsonSectorHeatTime_hasDerivAt hε hρ hγ ha ht hCorner)
  have hEq : wilsonSectorClosedGreen (L := L) hu huRe hm ε ρ γ a =ᶠ[𝓝 t]
      angledConvolutionPath4 L hu huRe m ∘ wilsonSectorHeatTime ε ρ γ a := by
    filter_upwards [Iio_mem_nhds ht] with v hv
    exact if_pos (show v < wilsonSectorFullEnd ε ρ γ a from hv)
  exact HasDerivAt.congr_of_eventuallyEq (𝕜 := ℝ) (F := Op) hD' hEq

section EndpointPath

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V]

/-- Continuity of the actual cumulants up to the slit-sector terminal
endpoint, with an independent heat ray and mass in every slot. -/
theorem wilsonSectorEndpointCumulant_continuousOn
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (hm : ∀ i, 0 < (m i*u i).re) {ε ρ γ a : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {b : ℝ} (hb : 0 < b)
    (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P) :
    ContinuousOn
      (wilsonEndpointCumulantOnGreen (P := P)
        (fun i ↦ wilsonSectorClosedGreen (hu i) (huRe i) (hm i) ε ρ γ a) G Q M n hb A)
      (Icc 0 (wilsonSectorFullEnd ε ρ γ a) ×ˢ univ) :=
  wilsonEndpointCumulant_continuousOn_green isCompact_Icc _
    (fun i ↦ wilsonSectorClosedGreen_continuousOn (hu i) (huRe i) (hm i) hε hρ hγ ha)
    G Q M n hn hb A hA hMom

end EndpointPath
end PAM4D
