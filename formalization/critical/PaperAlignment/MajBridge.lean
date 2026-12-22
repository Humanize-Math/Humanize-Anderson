import PaperAlignment.MajActual

/-! The delivery version uses a probability index and uniform
even-moment estimates. These imply the integral-cost conditions
without any change in the constants. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω Λ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure ξ] [SFinite π]
  {p a b r ρ : ℝ} {F R : Pieces.Tape → ℝ} {Y : Λ → Pieces.Tape → ℝ}
local notation "μ" => tapeLaw W
local notation "ν" => (Seed.product P : Measure (ℕ → Ω))

variable {n : ℕ}

theorem from_bound (hn : n ≠ 0) (hm : Measurable F) (hf : ∀ z, 0 ≤ F z)
    (h : Bound μ n F a) :
    Integrable (fun z => F z ^ (n:ℝ)) μ ∧ moment μ n F ≤ a := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hi : Integrable (fun z => F z ^ (n:ℝ)) μ := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (hf _)] using
      h.mem.integrable_norm_pow hn
  refine ⟨hi,?_⟩
  have hh : eLpNorm F (ENNReal.ofReal (n:ℝ)) μ ≤ ENNReal.ofReal a := by
    simpa only [ENNReal.ofReal_natCast] using h.upper
  rwa [moment_norm hp hm hf hi, ENNReal.ofReal_le_ofReal_iff h.pos] at hh

theorem from_raw (hn : n ≠ 0) (h : RawMajor W ρ n F a b r) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (π : ProbabilityMeasure Λ),
      HasSeries W (π : Measure Λ) ρ n (fun z => F (project W z)) a b r := by
  obtain ⟨hm,_,Λ,m,π,Z,S,hr,hZ,hz,hl,h₁,h₂,hR,he⟩ := h
  letI : MeasurableSpace Λ := m
  have hk (t : Λ) : Measurable (Z t) := hZ.comp measurable_prodMk_left
  have hf (t) := from_bound hn (hk t) (hz t) (h₁ t)
  have hg (t) : Integrable (fun z => Z t z ^ (2*(n:ℝ))) μ ∧ moment μ (2*n) (Z t) ≤ b := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      from_bound (by omega : 2*n ≠ 0) (hk t) (hz t) (h₂ t)
  have hs := from_bound hn hr.norm (fun _ => norm_nonneg _) hR.norm
  have hi {p u : ℝ} (hh : ∀ t, moment μ p (Z t) ≤ u) :
      Integrable (fun t => moment μ p (Z t)) (π : Measure Λ) ∧
      (∫ t, moment μ p (Z t) ∂(π : Measure Λ)) ≤ u := by
    have hu : Integrable (fun t => moment μ p (Z t)) (π : Measure Λ) := by
      refine (integrable_const u).mono' (moment_meas p hZ).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (moment_nonneg (hz t))]
      exact hh _
    exact ⟨hu,(integral_mono hu (integrable_const u) hh).trans_eq (by simp)⟩
  have ha := hi (fun t => (hf t).2)
  have hb := hi (fun t => (hg t).2)
  refine ⟨Λ,m,π,fun z => ‖F z‖,Z,fun z => ‖S z‖,?_,.of_forall fun _ => le_rfl⟩
  exact ⟨hm.norm,fun _ => norm_nonneg _,hZ,hz,hl,fun t => (hf t).1,fun t => (hg t).1,
    hr.norm,fun _ => norm_nonneg _,hs.1,ha.1,hb.1,ha.2,hb.2,hs.2,he⟩

#print axioms from_raw
end Critical.Majorant