import PAM4D.WilsonSectorDensity
import PAM4D.WilsonCumulantExteriorHeat

/-!
# Joint continuity on the entire moving-radius sector clock
-/

open Function MeasureTheory Polynomial Set
open scoped ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (V × Bool → T)

theorem wilsonSectorLogEndpointDensity_continuousOn
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P) :
    ContinuousOn (fun q : ℝ × Z ↦ wilsonSectorLogEndpointDensity (P := P)
        u m hu huRe hm hε hδ ρ γ a G Q M n A q.1 q.2)
      (Icc 0 (wilsonSectorFullEnd ε ρ γ a) ×ˢ univ) := by
  let t₁ := wilsonSectorFullEnd ε ρ γ a
  let U := Icc 0 t₁
  let K (i : V) := wilsonSectorClosedGreen (L := L) (hu i) (huRe i) (hm i) ε ρ γ a
  let b := δ*ε^2/2
  let w (v : ℝ) := δ*(wilsonLogRadius ε v)^2 - b
  have hb : 0 < b := by dsimp [b]; positivity
  have hw : Continuous w := (continuous_const.mul ((continuous_const.mul Real.continuous_exp).pow 2)).sub
    continuous_const
  have hw₀ (v : ℝ) (hv : v ∈ U) : 0 < w v := by
    have hExp : 1 ≤ Real.exp v := Real.one_le_exp_iff.mpr hv.1
    have hR : ε ≤ wilsonLogRadius ε v := by
      simpa only [wilsonLogRadius,mul_one] using mul_le_mul_of_nonneg_left hExp hε.le
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hR 2) hδ.le
    exact (show 0 < δ*ε^2-b by dsimp [b] at hb ⊢; linarith).trans_le (sub_le_sub_right h _)
  let F := wilsonEndpointCumulantOnGreen (P := P) K G Q M n hb A
  have hF : ContinuousOn F (U ×ˢ univ) :=
    wilsonSectorEndpointCumulant_continuousOn u m hu huRe hm hε hρ hγ ha G Q M n hn hb A hAM hMom
  have h := wilsonExteriorHeatTransport_continuousOn_family hw.continuousOn hw₀ hF
  refine h.congr ?_
  intro q hq
  have hK := wilsonEndpointCumulantOnGreen_heatTransport (hw₀ q.1 hq.1) hb K
    G Q M n hn A hAM hMom q.1 q.2
  have hEq : w q.1 + b = δ*(wilsonLogRadius ε q.1)^2 := sub_add_cancel _ _
  unfold wilsonSectorLogEndpointDensity
  change wilsonEndpointCumulantOnGreen (P := P) K G Q M n _ A q =
    wilsonExteriorHeatTransport (w q.1) (fun z ↦ F (q.1,z)) q.2
  rw [hK]
  congr
  exact hEq.symm

end PAM4D
