import PaperAlignment.EarlierUniScalar

/-! Initial covariance, mass and kinetic estimates under the physical scalar coordinate change. -/

noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open Trajectory Trajectory.Body Lifts Shield.Method.Vary Tangent Tangent.Match Tangent.Origin
open scoped FixedMass NNReal
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {c Q d g r a b M C ε Λ N L : ℝ} {T : Readings MatrixData}
local notation "TV" => Velocity MatrixData

theorem start_variance_change {k : ℝ} (hd : 0 < d) (hu : d ≤ 2) (he : |d-1| ≤ ε)
    (hc : |r^2*c| ≤ ε) (hε : ε ≤ 1) (hg : 0 ≤ g) (hgu : g ≤ 1)
    (hC : 0 ≤ C) (μ t u : ℝ)
    (hk : |k-d*g*(d*t+2*g*u)| ≤ ε*(d*g)*|d*t+2*g*u|+C*(d*g)^2*(|d*μ+r^2*c*u|+|u|)) :
    |k-g*t| ≤ 8*ε*g*|t|+(8+8*C)*g^2*(|μ|+|u|) := by
  obtain ⟨h₁,h₂,_,_,h₃⟩ := start_mass_noise hd hu he hc hε hg hgu μ t u
  have he₀ := (abs_nonneg _).trans he
  have hm := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ε*(d*g) by positivity)
  have ht : ε*(d*g)*(2*|t|+2*g*|u|) ≤ 4*ε*g*|t|+4*g^2*|u| := by
    refine le_trans (b := ε*(2*g)*(2*|t|+2*g*|u|)) (by gcongr) ?_
    linarith only [mul_le_mul_of_nonneg_right hε (show 0 ≤ g^2*|u| by positivity)]
  have hw : C*(d*g)^2*(|d*μ+r^2*c*u|+|u|) ≤ 8*C*g^2*(|μ|+|u|) := by
    refine le_trans (b := C*(2*g)^2*(2*|μ|+|u|+|u|)) (by gcongr) ?_
    exact le_of_eq (by ring)
  refine (abs_sub_le k (d*g*(d*t+2*g*u)) (g*t)).trans ?_
  refine (add_le_add (hk.trans (add_le_add (hm.trans ht) hw)) h₃).trans ?_
  linarith only [show 0 ≤ ε*g*|t| by positivity,show 0 ≤ g^2*|μ| by positivity]

def startSize (g M l μ t u : ℝ) := |l| *(g*M)+(|μ|+|t|+|u|)

def ScalarData (T : Readings MatrixData) (r c g d a b C Λ ε M : ℝ) : Prop :=
  ∀ l μ t u : ℝ,
    let X := startTrial r c g d a b l μ t u
    let P := |μ|+|t|+|u|
    let D := startSize g M l μ t u
    T.D 0 X ≤ 6*C*D ∧ |T.m 0 X + μ| ≤ 8*ε*P ∧
    |axisRead (T.z 0 X)-u| + T.F 0 X ≤ 4*Λ*g*(|l| *(g*M))+8*ε*P ∧
    T.U 0 X ≤ 48*Λ*g^3*D ∧
    |T.b 0 X-g*t| ≤ 8*ε*g*|t|+(8+8*C)*g^2*(|μ|+|u|)

theorem start_size_change (hd : 0 < d) (hu : d ≤ 2) (he : |d-1| ≤ ε)
    (hc : |r^2*c| ≤ ε) (hε : ε ≤ 1) (hg : 0 ≤ g) (hgu : g ≤ 1)
    (hM : 0 ≤ M) (l μ t u : ℝ) :
    |l| *(d*g*M)+(|d*μ+r^2*c*u|+|d*t+2*g*u|+|u|) ≤ 6*startSize g M l μ t u := by
  have h := (start_mass_noise hd hu he hc hε hg hgu μ t u).2.2.1
  unfold startSize
  linarith only [h,mul_le_mul_of_nonneg_right hu (show 0 ≤ |l| *g*M by positivity),
    show 0 ≤ |l| *g*M by positivity]

theorem scalar_data (hd : 0 < d) (hu : d ≤ 2) (he : |d-1| ≤ ε)
    (hc : |r^2*c| ≤ ε) (hε : ε ≤ 1) (hg : 0 ≤ g) (hgu : g ≤ 1)
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hi : initialData T (r^2*(d*a)) (d^2*b) C (d*g) (d*g*M) ε Λ) :
    ScalarData T r c g d a b C Λ ε M := by
  intro l μ t u X P D
  obtain ⟨hD,hm,hz,hU,hb⟩ := hi l (d*μ+r^2*c*u) (d*t+2*g*u) (u • scalarLine)
  simp only [scalar_norm] at hD hm hz hU hb
  have hs := start_size_change hd hu he hc hε hg hgu hM l μ t u
  obtain ⟨_,_,hp,hq,_⟩ := start_mass_noise hd hu he hc hε hg hgu μ t u
  have he₀ := (abs_nonneg _).trans he
  have hD₀ : 0 ≤ D := by unfold D startSize; positivity
  have hp₀ : 0 ≤ P := by unfold P; positivity
  refine ⟨hD.trans ((mul_le_mul_of_nonneg_left hs hC).trans_eq ?_),?_,?_,hU.trans ?_,
    start_variance_change hd hu he hc hε hg hgu hC μ t u hb⟩
  · unfold D; ring
  · refine (abs_le.mpr ⟨?_,?_⟩)
    all_goals
      change |T.m 0 X+(d*μ+r^2*c*u)| ≤ _ at hm
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hm.trans (mul_le_mul_of_nonneg_left hp he₀))
      obtain ⟨h₃,h₄⟩ := abs_le.mp hq
      unfold P
      linarith only [h₁,h₂,h₃,h₄,show 0 ≤ ε*|t| by positivity,
        show 0 ≤ ε*(|μ|+|u|) by positivity]
  · refine (add_le_add (start_axis_scalar u (T.z 0 X)) le_rfl).trans (hz.trans ?_)
    apply add_le_add
    · refine le_trans (b := Λ*(2*g)*(|l| *(2*g*M))) (by gcongr) ?_
      exact le_of_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hp he₀).trans (by
      change ε*(6*P) ≤ _
      linarith only [mul_nonneg he₀ hp₀])
  · refine le_trans (b := Λ*(2*g)^3*(6*D)) ?_ ?_
    · gcongr
    exact le_of_eq (by ring)

end Critical.Amplitude
end