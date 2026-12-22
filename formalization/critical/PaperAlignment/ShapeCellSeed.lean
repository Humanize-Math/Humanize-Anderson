import Critical.PairPrefixInitial
import Critical.MeanSeedHeight
import PaperAlignment.ShapeSeedClip

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan Force
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance segSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1100000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}



theorem segment_start_bound (φ χ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ)
    {α : ℝ} (hα : 0 < α) (hB : 0 < B) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope)
      {L c : ℝ}, v.p.Born W (segment φ χ t₀ ht₀) L B c →
      let i := v.p.i
      let g := coupling i.strength i.ε
      let r := Real.exp (start v)
      let ht := mul_pos hα (sq_pos_of_pos (Real.exp_pos (start v)))
      i.ε * (2*((segment φ χ t₀ ht₀).radius+3)) < 1 → 2*Real.pi*r ≤ 1 → 2*(α*r^2) ≤ 1 →
      g ≤ 1 → |c-1| < J*g^2/i.ε^2 → ∀ u : Fin n → UnitTorus × UnitTorus,
      ‖uvOrderedCumulant (supply P) (fun j => startEntry ht v (u j))‖ ≤
        C*g^(n+1)/r^(6*n) := by
  have hn' : 0 < n := by omega
  obtain ⟨A,hA,hg⟩ := segment_raw_bound φ χ hα n
  obtain ⟨D,hD,hd⟩ := segment_clip_bound φ χ hB hα hn'
  obtain ⟨Q,hQ,hq⟩ := segment_quad_bound φ χ m J hα hn'
  refine ⟨_,seedPrice_nonneg (n := n) hA (add_nonneg hQ hD),?_⟩
  intro t₀ ht₀ Ω _ P W s v L c hc i g r ht hclear hπ ht' hg' hm u
  have hr : 0 < r := Real.exp_pos _
  have hp : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he := (start_small hc).1
  let W₀ := Seed.copy W 0
  let Y (j) := rawEntry i ht (u j) ∘ Resampling.field (segment φ χ t₀ ht₀) W₀ i
  refine seed_price hA (add_nonneg hQ hD) hr hp hg' hn _ Y
    (fun j => drift c (α*r^2) (u j)) (fun _ => start_meas hc.origin _ _)
    (fun j => (raw_meas i ht (u j)).comp (Resampling.field_measurable (segment φ χ t₀ ht₀) W₀ i))
    (fun _ => start_mem hc.origin _ _) (raw_zero W₀ (segment φ χ t₀ ht₀) i ht hn u)
    (fun j => hg ht₀ W₀ i hr (by linarith only [ht']) (u j)) ?_
  intro j
  have h₁ := hq ht₀ W v hc hclear hπ ht' hg' hm (u j)
  have h₂ := hd ht₀ W₀ i hclear hr he ht' (u j)
  rw [add_mul,add_mul]
  exact slot_error hc ht (u j) (by positivity) (by positivity) hn' h₁ h₂

theorem segment_mean_height (φ χ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope)
      {L B c : ℝ}, v.p.Born W (segment φ χ t₀ ht₀) L B c →
      let i := v.p.i
      let g := coupling i.strength i.ε
      let r := Real.exp (start v)
      let ht := mul_pos hα (sq_pos_of_pos (Real.exp_pos (start v)))
      i.ε * (2*((segment φ χ t₀ ht₀).radius+3)) < 1 → 2*Real.pi*r ≤ 1 → 2*(α*r^2) ≤ 1 →
      g ≤ 1 → |c-1| < J*g^2/i.ε^2 → ∀ u,
      ‖∫ z, startEntry ht v u z ∂supply P‖ ≤ C*g^2/r^6 := by
  obtain ⟨Q,hQ,hq⟩ := segment_quad_bound φ χ m J hα (show 0 < (1:ℕ) by decide)
  obtain ⟨A,hA,hv⟩ := exists_physicalHeatVector_norm_le_inverse
  refine ⟨|J| * A^2/α^2+Q,by positivity,?_⟩
  intro t₀ ht₀ Ω _ P W s v L B c hc i g r ht hclear hπ ht' hg hm u
  have hr : 0 < r := Real.exp_pos _
  have he : r ≤ i.ε := (start_small hc).1
  have hh := hq ht₀ W v hc hclear hπ ht' hg hm u
  rw [Nat.cast_one] at hh
  have hb : |c-1| ≤ |J| * g^2/r^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le he 2) (abs_nonneg _)).trans
      (((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp hm).le.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
  have ht₁ : α*r^2 ≤ 1 := by linarith
  refine (mean_resolvent hc ht u (by positivity) hh).trans ?_
  refine (add_le_add (mul_le_mul hb (mul_le_mul (hv ht ht₁ u.1) (hv ht ht₁ u.2)
    (norm_nonneg _) (by positivity)) (by positivity) (by positivity)) le_rfl).trans_eq ?_
  field_simp
  ring

theorem segment_start_error (φ χ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ)
    {α : ℝ} (hα : 0 < α) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope)
      {L c : ℝ}, v.p.Born W (segment φ χ t₀ ht₀) L B c →
      let i := v.p.i
      let g := coupling i.strength i.ε
      let r := Real.exp (start v)
      let ht := mul_pos hα (sq_pos_of_pos (Real.exp_pos (start v)))
      i.ε * (2*((segment φ χ t₀ ht₀).radius+3)) < 1 → 2*Real.pi*r ≤ 1 → 2*(α*r^2) ≤ 1 →
      g ≤ 1 → |c-1| < J*g^2/i.ε^2 → ∀ z : Ends (Fin 2),
      ‖uvOrderedCumulant (supply P) (fun j => startEntry ht v (z (j,false),z (j,true))) -
        rawPair (Seed.copy W 0) (segment φ χ t₀ ht₀) i ht z‖ ≤ C*g^3/r^(6*2:ℕ) := by
  have hn' : 0 < (2:ℕ) := by decide
  obtain ⟨A,hA,hg⟩ := segment_raw_bound φ χ hα 2
  obtain ⟨D,hD,hd⟩ := segment_clip_bound φ χ hB hα hn'
  obtain ⟨Q,hQ,hq⟩ := segment_quad_bound φ χ m J hα hn'
  refine ⟨_,seedPrice_nonneg (n := 2) hA (add_nonneg hQ hD),?_⟩
  intro t₀ ht₀ Ω _ P W s v L c hc i g r ht hclear hπ ht' hg' hm z
  let u := fun j => (z (j,false),z (j,true))
  have hr : 0 < r := Real.exp_pos _
  have hp : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he := (start_small hc).1
  let W₀ := Seed.copy W 0
  let Y (j) := rawEntry i ht (u j) ∘ Resampling.field (segment φ χ t₀ ht₀) W₀ i
  refine shifted_seed_price hA (add_nonneg hQ hD) hr hp hg' (le_refl 2) (fun j => startEntry ht v (u j)) Y
    (fun j => drift c (α*r^2) (u j)) (fun _ => start_meas hc.origin _ _)
    (fun j => (raw_meas i ht (u j)).comp (Resampling.field_measurable (segment φ χ t₀ ht₀) W₀ i))
    (fun _ => start_mem hc.origin _ _)
    (fun j => hg ht₀ W₀ i hr (by linarith only [ht']) (u j)) ?_
  intro j
  have h₁ := hq ht₀ W v hc hclear hπ ht' hg' hm (u j)
  have h₂ := hd ht₀ W₀ i hclear hr he ht' (u j)
  rw [add_mul,add_mul]
  exact slot_error hc ht (u j) (by positivity) (by positivity) hn' h₁ h₂

end Critical.Shield.Alarm.OffBall.Source.Boot
