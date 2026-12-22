import Critical.AnnulusFrozenCoincide

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenFlowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 50000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < n) (d : Sample (Space Ω))
  (fit : Fits s N n m.width.B) (good : s.Good N n)
  (hg : d.ref.D = (matrixKinetic G hG).D) (hp : Principal d.ref)
  (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, d.V ω (torusMultiplication χ u) =
    torusMultiplication χ (d.V ω u))
  (hc : ∀ ω, τ*‖d.V ω‖ ≤ 1/8)
include fit good hg hp hv hc

theorem before_eq (j : ℕ) (hj : j ≤ r.k) :
    let a := matrixHeat G hG
    let p := pick (hd₀) s.small a
    ((rule W m r a n).flow r hn d).before d j =
      ((m.rawRule W r p n).flow r hn d).before d j := by
  intro a p
  refine coincide r (rule W m r a n) (m.rawRule W r p n) hn d ?_ j hj
  intro l hl e
  exact decision_eq W m r a l e (fun z =>
    gap W m r hG hn d fit good hg hp hv z (hc z) l hl.le _
      (r.step l hl).1 (r.drift l hl).2)

theorem fixed_flow (hclose : matrixCube G ((δ₀)/256)) (j : ℕ) (hj : j ≤ r.k) :
    let a := matrixHeat G hG
    let p := fixed (hd₀) s.small
    (((rule W m r a n).flow r hn d).layer d j).start =
      (((m.rule W r p n).flow r hn d).layer d j).start := by
  have he := before_eq W m r hG hn d fit good hg hp hv hc j hj
  dsimp only at he
  rw [pinned (hd₀) s.small (close_matrix hG (hd₀) hclose)] at he
  rw [← fixed_rule_eq W m r] at he
  exact he

end Critical.Shield.Frozen

