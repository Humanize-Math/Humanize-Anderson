import PaperAlignment.KineticTightStrong
import Critical.AlarmCorrectionTests

/-! Compact tests at arbitrary centers in the original torus. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionRayBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {b : ℕ → Window} {δ : ℝ} {e : EuclideanRealL2} {F : KineticMatrix}
structure CubeRays (F : KineticMatrix) {b : ℕ → Window} (p : ∀ n, Ray (b n) δ) (e : EuclideanRealL2) : Prop where
  size : ‖e‖ ≤ 1
  period : Tendsto (fun n => (b n).L) atTop atTop
  width : ∃ B, ∀ n, (b n).width ≤ B*Real.sqrt (b n).t
  matrix : ∃ (G : ℕ → KineticMatrix) (hg : ∀ n, matrixCube (G n) (1/8)),
    Tendsto G atTop (𝓝 (Fᵀ*F)) ∧ ∀ n, (b n).a = matrixHeat (G n) (hg n)
  reality : ∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u
  weak : ∀ f, Tendsto (fun n => ⟪f,(p n).image⟫_ℝ) atTop (𝓝 ⟪f,e⟫_ℝ)

variable {p : ∀ n, Ray (b n) δ}

theorem extract_cube_rays (hp : Tendsto (fun n => (b n).L) atTop atTop)
    {B : ℝ} (hw : ∀ n, (b n).width ≤ B*Real.sqrt (b n).t)
    {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hG : Tendsto G atTop (𝓝 (Fᵀ*F))) (ha : ∀ n, (b n).a = matrixHeat (G n) (hg n))
    (hr : ∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u) :
    ∃ (ρ : ℕ → ℕ) (e : EuclideanRealL2), StrictMono ρ ∧
      CubeRays F (b := b ∘ ρ) (fun n => p (ρ n)) e := by
  obtain ⟨ρ,e,hρ,he,h⟩ := weak_chart (fun n => (b n).z) (fun n => (b n).L)
    (fun n => ⟨(b n).lpos⟩) (fun n => (p n).low.u) (fun n => (p n).low.unit.le)
  exact ⟨ρ,e,hρ,he,hp.comp hρ.tendsto_atTop,⟨B,fun n => hw (ρ n)⟩,
    ⟨G ∘ ρ,fun n => hg (ρ n),hG.comp hρ.tendsto_atTop,fun n => ha (ρ n)⟩,
    fun n => hr (ρ n),h⟩

namespace CubeRays
variable (a : CubeRays F p e)

include a

theorem sub {ρ : ℕ → ℕ} (hρ : StrictMono ρ) : CubeRays F (b := b ∘ ρ) (fun n => p (ρ n)) e := by
  obtain ⟨B,hw⟩ := a.width
  obtain ⟨G,hg,hG,ha⟩ := a.matrix
  exact ⟨a.size,a.period.comp hρ.tendsto_atTop,⟨B,fun n => hw (ρ n)⟩,
    ⟨G ∘ ρ,fun n => hg (ρ n),hG.comp hρ.tendsto_atTop,fun n => ha (ρ n)⟩,
    fun n => a.reality (ρ n),fun f => (a.weak f).comp hρ.tendsto_atTop⟩

theorem pair (f : EuclideanRealL2) : Tendsto (fun n =>
    (⟪(b n).view.adjoint f,((p n).low.u:UnitTorusL2)⟫_ℂ).re) atTop (𝓝 ⟪e,f⟫_ℝ) := by
  rw [real_inner_comm f e]
  simp only [Window.lift_pair]
  exact a.weak f



theorem tight : Tight b (fun n => (p n).low.u) e := by
  obtain ⟨B,hB⟩ := a.width
  exact ⟨a.period,⟨1,zero_le_one,fun n => ((p n).norm (a.reality n)).le⟩,a.reality,a.weak,
    fun ε hε => ⟨B+2,.of_forall fun n => ((p n).small (hB n)).trans_lt (sq_pos_of_pos hε)⟩⟩

variable (h : F.det ≠ 0)
theorem corr {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {τ : ℝ} (ht : 0 < τ)
    (hts : Tendsto (fun n => s n / (b n).t) atTop (𝓝 τ)) :
    Tendsto (fun n => (b n).t *
      (⟪Screen.corr (b n).a (s n) (p n).low.u,((p n).low.u:UnitTorusL2)⟫_ℂ).re)
      atTop (𝓝 ⟪e,correction h ht e⟫_ℝ) := by
  obtain ⟨G,hg,hG,ha⟩ := a.matrix

  exact a.tight.quadratic h hg hG ha hs ht hts

theorem kernel {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {τ : ℝ} (ht : 0 < τ)
    (hts : Tendsto (fun n => s n / (b n).t) atTop (𝓝 τ)) :
    Tendsto (fun n =>
      let v := ((p n).low.u:UnitTorusL2)
      (b n).t * (⟪(Screen.corr (b n).a (s n) - Screen.corr (b n).a (b n).t) v,v⟫_ℂ).re)
      atTop (𝓝 ⟪e,(correction h ht - correction h zero_lt_one) e⟫_ℝ) := by
  have he := a.corr h (fun n => (b n).pos) zero_lt_one
    (tendsto_const_nhds.congr' (.of_forall fun n => (div_self (b n).pos.ne').symm))
  simp only [ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re,mul_sub,inner_sub_right]
  exact (a.corr h hs ht hts).sub he


end CubeRays
end Critical.Modes.Anisotropic
