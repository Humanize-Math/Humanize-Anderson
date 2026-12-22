import Critical.AnnulusFrozenRule
import Critical.AnnulusFrozenSlack

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenGeometryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < n) (b : Sample (Space Ω))

theorem shifted_geometry {H : KineticMatrix} (hH : matrixCube H (1/8))
    (hc : ∀ t : ℝ, 0 < t →
      ‖Screen.corr (matrixHeat G hG) t - Screen.corr (matrixHeat H hH) t‖ ≤ (δ₀)/16/t)
    (fit : Fits s N n m.width.B) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Space Ω) :
    let a := matrixHeat G hG
    ((rule W m r a n).flow r hn b).Geometry b ω (matrixHeat H hH) := by
  intro a
  exact Basic.shifted m r hG hn b (rule W m r a n) (m.input W r n)
    (fun _ _ => rfl) hH hc fit hg hv ω

theorem geometry (fit : Fits s N n m.width.B) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Space Ω) :
    let a := matrixHeat G hG
    ((rule W m r a n).flow r hn b).Geometry b ω a :=
  shifted_geometry W m r hG hn b hG (fun _ ht => by
    rw [sub_self,norm_zero]; have := s.pos; positivity) fit hg hv ω

theorem gap (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hg : b.ref.D = (matrixKinetic G hG).D) (hp : Principal b.ref)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u))
    (ω : Space Ω) (hc : τ*‖b.V ω‖ ≤ 1/8)
    (j : ℕ) (hj : j ≤ r.k) (t : ℝ) (hl : r.t j ≤ t) (hu : t ≤ (1+10*s.δ/2)*r.t j) :
    let a := matrixHeat G hG
    let f := (rule W m r a n).flow r hn b
    Screen.Lower a (Screen.form (((f.layer b j).start).A ω)) t (10*s.δ) := by
  intro a f
  let d := f.run b ω hp hc good (geometry W m r hG hn b fit hg hv ω)
  have he : d.t j = r.t j := f.time b j
  exact d.evolution.at_radius hj (he.le.trans hl) (by rw [he]; exact hu)

end Critical.Shield.Frozen
