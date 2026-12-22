import PAM4D.WilsonSectorClosedClock
import PAM4D.WilsonSectorEntryDilation
import PAM4D.TorusContinuousSector

/-!
# Physical mixed-sector Wilson endpoint density
-/

open Function MeasureTheory Polynomial
open scoped ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonSectorLogEndpointDensity (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a : ℝ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (A : Ω → C(T,ℂ)) (t : ℝ) (z : V × Bool → T) : ℂ :=
  let r := wilsonLogRadius ε t
  let hb : 0 < δ*r^2 := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
  wilsonEndpointCumulantOnGreen (P := P)
    (fun i ↦ wilsonSectorClosedGreen (hu i) (huRe i) (hm i) ε ρ γ a) G Q M n hb A (t,z)

theorem wilsonSectorLogEndpointDensity_eq_heat
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (hm : ∀ i, 0 < (m i*u i).re) {ε δ ρ γ a t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hγ : 0 < γ) (ha : 0 < a) (hδ : 0 < δ) (ht : t < wilsonSectorFullEnd ε ρ γ a)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (A : Ω → C(T,ℂ)) (z : V × Bool → T) :
    let s := wilsonSectorHeatTime ε ρ γ a t
    let r := wilsonSectorRadius ρ γ a s
    let hr : 0 < r := by
      dsimp [r,s]
      rw [wilsonSectorRadius_heatTime hε hρ hγ ha ht]
      positivity
    wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A t z =
      uvOrderedCumulant P (fun i ω ↦ wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i)
        (M i) (n i) (mul_pos hδ (sq_pos_of_pos hr)) s (A ω) (z (i,false)) (z (i,true))) := by
  intro s r hr
  have hr' : r = wilsonLogRadius ε t := by
    dsimp [r,s,wilsonLogRadius]
    exact wilsonSectorRadius_heatTime hε hρ hγ ha ht
  unfold wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
  simp only [wilsonSectorClosedGreen,if_pos ht,hr']
  rfl

theorem wilsonSectorLogEndpointDensity_zero
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (hm : ∀ i, 0 < (m i*u i).re) {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hερ : ε ≤ ρ) (hγ : 0 < γ) (ha : 0 < a) (G Q : V → ℂ[X]) (M n : V → ℕ)
    (A : Ω → C(T,ℂ)) :
    wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A 0 =
      wilsonSectorEntryEndpointDensity (P := P) hε hδ u m hu huRe G Q M n A := by
  have hShort : 0 ≤ wilsonShortEnd ε ρ :=
    Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa only [one_mul] using hερ))
  have hFull : 0 < wilsonSectorFullEnd ε ρ γ a := by
    rw [wilsonSectorFullEnd_eq ha]
    exact add_pos_of_nonneg_of_pos hShort (by positivity)
  funext z
  unfold wilsonSectorLogEndpointDensity wilsonSectorEntryEndpointDensity wilsonEndpointCumulantOnGreen
    wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
  simp only [wilsonSectorClosedGreen,if_pos hFull,wilsonSectorHeatTime_zero hε hερ ha,
    wilsonLogRadius,Real.exp_zero,mul_one]

theorem wilsonSectorLogEndpointDensity_terminal
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (hm : ∀ i, 0 < (m i*u i).re) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (ρ γ a : ℝ) (G Q : V → ℂ[X]) (M n : V → ℕ) (A : Ω → C(T,ℂ)) :
    let t := wilsonSectorFullEnd ε ρ γ a
    let hb : 0 < δ*(wilsonLogRadius ε t)^2 := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
    wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A t =
      fun z ↦ wilsonEndpointCumulantOnGreen (P := P)
        (fun i _ ↦ torusContinuousSectorResolvent (m i)) G Q M n hb A (t,z) := by
  intro t hb
  funext z
  have ht : ¬ t < wilsonSectorFullEnd ε ρ γ a := lt_irrefl _
  unfold wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen
  simp only [wilsonSectorClosedGreen,if_neg ht,
    torusContinuousSectorResolvent_eq_ray (L := L) (hu _) (huRe _) (hm _)]

end PAM4D
