import Critical.MaskGeometry
import Critical.MaskOptimizerMap

/-! The variational test is evaluated only in the positive regime.
The gap is obtained from the thresholds of the rule itself. Its proof
does not use any stochastic estimate on activations. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < n) (b : Sample (Space Ω))

theorem gap (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hg : b.ref.D = (matrixKinetic G hG).D) (hp : Principal b.ref)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u))
    (ω : Space Ω) (hc : τ*‖b.V ω‖ ≤ 1/8)
    (j : ℕ) (hj : j ≤ r.k) (t : ℝ) (hl : r.t j ≤ t) (hu : t ≤ (1+10*s.δ/2)*r.t j) :
    let a := matrixHeat G hG
    let f := (m.rule W r a n).flow r hn b
    Screen.Lower a (Screen.form (((f.layer b j).start).A ω)) t (10*s.δ) := by
  intro a f
  let d := f.run b ω hp hc good (m.geometry W r hG hn b fit hg hv ω)
  have he : d.t j = r.t j := f.time b j
  exact d.evolution.at_radius hj (he.le.trans hl) (by rw [he]; exact hu)

end Method

theorem Probes.dirichlet {Z : Type} [MeasurableSpace Z] (v : Probes) (b : Sample Z)
    (a : RealAxis.HeatSymbol) (ω : Z) {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form (b.A ω)) t δ) (R : ℝ) (y : UnitTorus) :
    v.run b a t R ω y =
      score (fun i => (⟪v.p i y,Local.dirichlet (testing R y) ht hd hg (v.p i y)⟫_ℂ).re/t) := by
  unfold Probes.run
  exact congrArg score (funext fun i => Local.reading_eq _ ht hd hg _)

end Critical.Shield
