import PaperAlignment.AnchorScreen

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance anchorNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < n) (b : Sample Z)

variable {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8))


variable (b₀ : Sample (Space Ω))

/-- The gap persists for a second measurement symbol. In particular the
second symbol may be that of the physical matrix. -/
theorem reference_near_gap {H : KineticMatrix} (hH : matrixCube H (1/8))
    (hnear : ∀ i j, |Gₐ i j - H i j| ≤ ε) (he : 0 ≤ ε) (hb : 32*ε ≤ (δ₀)/8)
    (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hg : b₀.ref.D = (matrixKinetic G hG).D) (hp : Principal b₀.ref)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b₀.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b₀.V ω u))
    (ω : Space Ω) (hc : τ*‖b₀.V ω‖ ≤ 1/8)
    (j : ℕ) (hj : j ≤ r.k) (t : ℝ) (hl : r.t j ≤ t) (hu : t ≤ (1+10*s.δ/2)*r.t j) :
    let a := matrixHeat Gₐ hₐ
    let f := (m.rawRule W r a n).flow r hn b₀
    Screen.Lower (matrixHeat H hH) (Screen.form (((f.layer b₀ j).start).A ω)) t (10*s.δ) := by
  intro a f
  let d := f.run b₀ ω hp hc good (reference_boxes m r hG hn b₀
    (m.rawRule W r a n) (m.input W r n) (fun _ _ => rfl) hH
    (fun t ht => (Freeze.corr_sharp hₐ hH ht he hnear).trans
      (div_le_div_of_nonneg_right hb ht.le)) fit hg hv ω)
  have he : d.t j = r.t j := f.time b₀ j
  exact d.evolution.at_radius hj (he.le.trans hl) (by rw [he]; exact hu)



theorem reference_small (s : Setup β) :
    ∀ᶠ n : ℝ in atTop, 0 ≤ (n^4)⁻¹ ∧ 32*(n^4)⁻¹ ≤ 10*s.δ/8 := by
  have ht := (tendsto_pow_atTop (α := ℝ) (show (4:ℕ) ≠ 0 by decide)).inv_tendsto_atTop
  filter_upwards [ht.eventually (ge_mem_nhds
    (show (0:ℝ) < 10*s.δ/8/32 by have := s.pos; positivity))] with n hn
  change (n^4)⁻¹ ≤ 10*s.δ/8/32 at hn
  exact ⟨by positivity,by linarith only [hn]⟩

end Critical.Shield.Frozen
