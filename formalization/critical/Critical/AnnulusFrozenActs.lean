import Critical.AnnulusFrozenGeometry

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenActsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 38000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

private def pulse (U : Z → C(UnitTorus, ℝ)) (h : @Measurable _ _ _ (borel _) U)
    (hu : ∀ z x, U z x ∈ Set.Icc (0:ℝ) 1) : Paint Z :=
  ⟨fun _ => U,fun _ => h,fun _ => hu⟩

theorem update_eq (f g : Rule Z) (hn : 0 < n) (d : Sample Z)
    (j : ℕ) (he : f.m j d = g.m j d) :
    f.update r hn j d = g.update r hn j d := by
  let act (p : Paint Z) := ((p.flow r hn).atStep j d).sample (fun _ => true)
  change act (pulse _ (f.meas j d) (f.range j d)) =
    act (pulse _ (g.meas j d) (g.range j d))
  apply congrArg act
  unfold pulse
  congr 1
  exact funext fun _ => he

theorem decision_eq (a : HeatSymbol) (j : ℕ) (d : Sample (Space Ω))
    (hg : ∀ z, Screen.Lower a (Screen.form (d.A z)) (r.t (j+1)) (δ₀)) :
    (rule W m r a n).m j d = (m.rawRule W r (pick (hd₀) s.small a) n).m j d := by
  funext z
  ext x
  let η := m.input W r n j
  let hw := Real.sqrt_pos.mpr (r.pos (j+1))
  change ψ ((test m r a n j d).smooth m.d hw z x + j₀ (η z x)) =
    ψ ((m.rawTest r (pick (hd₀) s.small a) n j d).smooth m.d hw z x + j₀ (η z x))
  simp only [Choice.smooth,clean m r a j d z (hg z)]


end Critical.Shield.Frozen

