import Critical.OrdinarySeedOne

/-! Joint smallness and spatial decay of the mean kernel. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 240000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}


theorem mean_exponential (φ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ)
    {α : ℝ} (hα : 0 < α) (hα' : α = 1/16) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope)
      {L B c : ℝ}, v.p.Born W φ L B c →
      let i := v.p.i
      let g := coupling i.strength i.ε
      let r := Real.exp (start v)
      let ht := mul_pos hα (sq_pos_of_pos (Real.exp_pos (start v)))
      i.ε * (2*(φ.radius+3)) < 1 → 2*Real.pi*r ≤ 1 → 2*(α*r^2) ≤ 1 →
      g ≤ 1 → |c-1| < J*g^2/i.ε^2 → ∀ u,
      ‖∫ z, startEntry ht v u z ∂supply P‖ ≤ C*g^2/r^6 * Real.exp (-(η*(dist u.1 u.2/r))) := by
  obtain ⟨Q,η,hQ,hη,hq⟩ := quad_spread φ m J hα (show 0 < (1:ℕ) by decide)
  obtain ⟨A,hA,hv⟩ := diagonal_spread η
  refine ⟨|J| * A+Q,η,by positivity,hη,?_⟩
  intro Ω _ P W s v L B c hc i g r ht hclear hπ ht' hg hm u
  have hr : 0 < r := Real.exp_pos _
  have he : r ≤ i.ε := (start_small hc).1
  have hh := hq W v hc hclear hπ ht' hg hm u
  rw [Nat.cast_one] at hh
  have hb : |c-1| ≤ |J| * g^2/r^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le he 2) (abs_nonneg _)).trans
      (((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp hm).le.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
  have h₀ : α*r^2 = 1/16*r^2 := by rw [hα']
  refine (exact_mean hc ht u (by positivity) hh).trans ?_
  refine (add_le_add (mul_le_mul hb (hv hr ht h₀ ht' u.1 u.2) (norm_nonneg _) (by positivity))
    (le_refl _)).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Source.Boot
