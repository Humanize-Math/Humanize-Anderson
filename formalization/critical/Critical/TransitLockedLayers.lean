import Critical.TransitLockedFlow

noncomputable section
namespace Critical.Shield.Locked
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance transitLockedLayersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 96000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)


theorem layers_eq (f g : Rule Z) (hn : 0 < n) (d : Sample Z)
    (h : ∀ l < r.k, let e := (f.flow r hn d).before d l
      f.m l e = g.m l e) (j : ℕ) (hj : j < r.k) :
    (f.flow r hn d).before d j = (g.flow r hn d).before d j ∧
    (f.paint r hn d).m j = (g.paint r hn d).m j := by
  have he := Frozen.coincide r f g hn d h j hj.le
  refine ⟨he,?_⟩
  have ha := h j hj
  exact (f.equation r hn d j).trans (ha.trans
    ((congrArg (g.m j) he).trans (g.equation r hn d j).symm))

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < n) (d : Sample (Space Ω))
  (fit : Fits s N n m.width.B) (good : s.Good N n)
  (hg : d.ref.D = (matrixKinetic G hG).D) (hp : Principal d.ref)
  (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, d.V ω (torusMultiplication χ u) =
    torusMultiplication χ (d.V ω u))
  (hc : ∀ ω, τ*‖d.V ω‖ ≤ 1/8)
include fit good hg hp hv hc

/-- The input sample and the continuous mask agree before sampling any individual cell. -/
theorem branches (j : ℕ) (hj : j < r.k) :
    let a := matrixHeat G hG
    let f := rule W m r a n
    let g := m.rule W r a n
    (f.flow r hn d).before d j = (g.flow r hn d).before d j ∧
    (f.paint r hn d).m j = (g.paint r hn d).m j := by
  intro a f g
  exact layers_eq r f g hn d (current_mask W m r hG hn d fit good hg hp hv hc) j hj

end Critical.Shield.Locked
