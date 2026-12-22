import PaperAlignment.PowerLensShell
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shortRelayLensesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat

open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2


theorem short_twin_columns (q : Plan β) {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        s.potentialAt l w z (u:H) = s.potentialAt l w z' (u:H)) →
      let a := h.contact hl ht
      ‖a.G z (shortNormal a hτ y) - a.G z' (shortNormal a hτ y)‖ ≤
        C*(Real.exp t)⁻¹^2*Real.exp (-(γ*(R/Real.exp t))) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.short_twin_shell q.beta hc hτ huτ
  refine ⟨C,γ/5,hC,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs x y R hR hx z z' he a
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hb₀ : a.S ≤ 1 := hy.trans_le (pow_le_one₀ hr.le hs.1)
  have hb' := Tangent.Reading.base_lower a hb₀
  let p := a.medium h.cube z rfl hy
  let p' := a.medium h.cube z' rfl hy
  have h₁ : Decay.Prepared p.U r heatCost := h.prior_prepared hl ht hr hy z
  have h₂ : Decay.Prepared p'.U r heatCost := h.prior_prepared hl ht hr hy z'
  let ρ := R/5/r
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hxy : dist x y ≤ ρ/48*r := by
    refine hx.trans_eq ?_
    unfold ρ
    field_simp
    ring
  have hh (u : UnitTorusDomain) (hu : Screen.Supported u (testing (ρ*r) x)) :
      p.U (u:H) = p'.U (u:H) := by
    rw [show ρ*r = R/5 by unfold ρ;field_simp;ring] at hu
    have hu' := he u hu
    rw [h.potential,h.potential] at hu'
    exact hu'
  rw [show γ/5*(R/Real.exp t) = γ*ρ by unfold ρ r;ring]
  exact hf hr hs.1 hs.2 (mul_pos hτ a.positive) (by rw [hy]) h.cube p p' h₁ h₂
    a.base_pos (hy.symm.trans_le hb') hρ hxy hh


/-- A common set of constants for the resolved input and the free graph norm,
at all intermediate radii and arbitrary tail distance. -/
theorem short_early_columns (q : Plan β) {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → ∀ z x,
      let a := h.contact hl ht
      ∀ {r L E : ℝ}, 0 < r → 1 ≤ L → C ≤ L → ‖a.b.V z‖ ≤ L/a.S →
      C*Real.exp (-(γ*(r/Real.exp t))) ≤ E →
      EarlyLeg a z (shortNormal a hτ x) x r (12*L^2) E := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.short_warm_shell q.beta hc hτ huτ
  refine ⟨C,γ,hC,hγ,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs z x
  let a := h.contact hl ht
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  let p := a.medium h.cube z rfl hy
  have h₁ : Decay.Prepared p.U r heatCost := h.prior_prepared hl ht hr hy z
  have hb₀ : a.S ≤ 1 := hy.trans_le (pow_le_one₀ hr.le hs.1)
  have hb' := Tangent.Reading.base_lower a hb₀
  have ht₀ := hf hr hs.1 hs.2 (mul_pos hτ a.positive) (by rw [hy]) h.cube p h₁ a.base_pos
    (hy.symm.trans_le hb') x
  dsimp only at ht₀
  intro b R L E hR hL hC' hV hE
  have ha := a.positive
  have hF : ‖shortNormal a hτ x‖ ≤ L/a.S^2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hC' (sq_nonneg _))
    rw [hy,←pow_mul,div_eq_mul_inv C,←inv_pow]
    exact ht₀.1
  have hG : ‖a.G z (shortNormal a hτ x)‖ ≤ L/a.S := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hC' ha.le)
    rw [hy,div_eq_mul_inv C,←inv_pow]
    exact ht₀.2.1
  refine ⟨hG.trans (div_le_div_of_nonneg_right (by nlinarith only [hL]) ha.le),
    early_graph a hL hV hF hG,?_⟩
  obtain ⟨v,hv,he⟩ := ht₀.2.2 (R/r) (by positivity)
  rw [div_mul_cancel₀ _ hr.ne'] at hv
  refine ⟨v,hv,?_⟩
  change ‖a.G z (shortNormal a hτ x) - (v:H)‖ ≤ E/a.S
  refine he.trans (le_trans ?_ (div_le_div_of_nonneg_right hE ha.le))
  rw [hy,div_eq_mul_inv (C*_),←inv_pow]
  unfold r
  exact le_of_eq (by ring)


structure ShortPulseInitial (q : Plan β) {τ : ℝ} (hτ : 0 < τ) where
  C : ℝ
  γ : ℝ
  pos : 0 < γ
  leg : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {R L : ℝ}, 0 < R → 1 ≤ L → C ≤ L → C ≤ R/Real.exp t →
      let a := h.contact hl ht
      (∀ z, ‖a.b.V z‖ ≤ L/a.S) →
      (∀ z x, EarlyLeg a z (shortNormal a hτ x) x (initialRadius R) (12*L^2)
        (initialError γ R t)) ∧
      ∀ {x y : UnitTorus}, dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        s.potentialAt l w z (u:H) = s.potentialAt l w z' (u:H)) →
      ‖a.G z (shortNormal a hτ y) - a.G z' (shortNormal a hτ y)‖ ≤ initialError γ R t/a.S

theorem short_initial_lenses (q : Plan β) {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) : Nonempty (ShortPulseInitial q hτ) := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := short_early_columns q hτ huτ
  obtain ⟨D,ε,hD,hε,hg⟩ := short_twin_columns q hτ huτ
  let γ := min (δ/20000000) ε/2
  have hγ : 0 < γ := by unfold γ; positivity
  let L₀ := max C D
  refine ⟨⟨max C (L₀/γ),γ,hγ,?_⟩⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs R L hR hL hc hd a hV
  have h₁ := (max_le_iff.mp hc).1
  have h₂ : L₀ ≤ Real.exp (γ*(R/Real.exp t)) := by
    have hh := (div_le_iff₀' hγ).mp (max_le_iff.mp hd).2
    exact hh.trans (by linarith only [Real.add_one_le_exp (γ*(R/Real.exp t))])
  have absorb {Y b : ℝ} (hy : Y ≤ L₀) (hb : 2*γ ≤ b) :
      Y*Real.exp (-(b*(R/Real.exp t))) ≤ initialError γ R t := by
    refine (mul_le_mul_of_nonneg_right (hy.trans h₂) (Real.exp_pos _).le).trans ?_
    rw [initialError,←Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ R/Real.exp t)]
  have he : 2*γ = min (δ/20000000) ε := by unfold γ;ring
  constructor
  · intro z x
    refine hf h hl ht hs z x (by unfold initialRadius;positivity) hL h₁ (hV z) ?_
    rw [show δ*(initialRadius R/Real.exp t) = δ/20000000*(R/Real.exp t) by
      unfold initialRadius; ring]
    exact absorb (le_max_left _ _) (he.le.trans (min_le_left _ _))
  intro x y hxy z z' hU
  have hy : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
  refine (hg h hl ht hs hR.le hxy hU).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (absorb (show D ≤ L₀ from le_max_right _ _) (he.le.trans (min_le_right _ _))) a.positive.le)
  rw [hy,div_eq_mul_inv (D*_),←inv_pow]
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary


end
