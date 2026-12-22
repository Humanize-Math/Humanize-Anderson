import Critical.AnnulusFrozenRoom

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenAlarmInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

theorem alarm_le (ha : Above a b) {j : ℕ} (d : Sample Z) {x : UnitTorus} {z : Z}
    (hg : Screen.Lower a (Screen.form (d.A z)) (r.t (j+1)) (δ₀))
    (h : m.alarm r b n j d x z) : m.alarm r a n j d x z := by
  obtain ⟨y,hy,hu|hu⟩ := h
  · exact ⟨y,hy,Or.inl (hu.trans_le (ha.score (r.pos _) (hd₀) _ d hg _ y))⟩
  refine ⟨y,hy,Or.inr (lt_of_not_ge ?_)⟩
  intro hi
  exact not_le_of_gt hu (ha.ray (r.pos _) (mul_pos (by norm_num) (hd₀)) hi)

theorem physical_alarms {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hclose : matrixCube G ((δ₀)/256)) (hn : 0 < n) (d : Sample (Space Ω))
    (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hg : d.ref.D = (matrixKinetic G hG).D) (hp : Principal d.ref)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, d.V ω (torusMultiplication χ u) =
      torusMultiplication χ (d.V ω u))
    (hc : ∀ ω, τ*‖d.V ω‖ ≤ 1/8)
    (j : ℕ) (hj : j < r.k) (u : Fin (r.tiles j).n) :
    let a := matrixHeat G hG
    let p := fixed (hd₀) s.small
    let f := m.rule W r p n
    (((f.paint r hn d).masks r).cell j).event u ⊆
      {ω | m.alarm r a n j (((f.flow r hn d).layer d j).start) ((r.tiles j).center u) ω} := by
  intro a p f ω hω
  have he : Above a p := by
    have hh := above (hd₀) s.small a
    rw [pinned _ _ (close_matrix hG (hd₀) hclose)] at hh
    exact hh
  have hl := gap W m r hG hn d fit good hg hp hv ω (hc ω) j hj.le _
    (r.step _ hj).1 (r.drift _ hj).2
  dsimp only at hl
  have hu := fixed_flow W m r hG hn d fit good hg hp hv hc hclose j hj.le
  dsimp only at hu
  rw [hu] at hl
  exact alarm_le m r he _ hl (m.alarms W r p hn d j u hω)

end Critical.Shield.Frozen

