import Critical.AnnulusFrozenActs

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenCoincideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 50000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

theorem coincide (f g : Rule Z) (hn : 0 < n) (d : Sample Z)
    (h : ∀ j < r.k, let e := (f.flow r hn d).before d j
      f.m j e = g.m j e) (j : ℕ) (hj : j ≤ r.k) :
    (f.flow r hn d).before d j = (g.flow r hn d).before d j := by
  refine (f.before r hn d j).trans (Eq.trans ?_ (g.before r hn d j).symm)
  induction j with
  | zero => rfl
  | succ j ih =>
    have hh := h j hj
    rw [f.before r hn d j] at hh
    exact (update_eq r f g hn (f.state r hn d j) j hh).trans
      (congrArg (g.update r hn j) (ih (Nat.le_of_succ_le hj)))

end Critical.Shield.Frozen

