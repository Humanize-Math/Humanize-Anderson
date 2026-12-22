import PaperAlignment.MajCenter
import PaperAlignment.MajHilbert
import PaperAlignment.MajRare
import PaperAlignment.MajScale

/-! The local estimates apply to the norm of the target on
the original Gaussian probability space. -/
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

variable {H : Type*} [NormedAddCommGroup H] {X : (ℕ → Ω) → H}

def HasSeries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (π : Measure Λ) (ρ p : ℝ) (X : (ℕ → Ω) → H) (a b r : ℝ) : Prop :=
  ∃ F Y R, BallSeries W π ρ p F a b r Y R ∧ ∀ᵐ z ∂ν, ‖X z‖ ≤ F (project W z)

namespace HasSeries

omit [SFinite π] in
theorem multiply (h : HasSeries W π ρ p X a b r)
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 H]
    {c : (ℕ → Ω) → 𝕜} (hc : ∀ᵐ z ∂ν, ‖c z‖ ≤ 1) :
    HasSeries W π ρ p (fun z => c z • X z) a b r := by
  obtain ⟨F,Y,R,h,hx⟩ := h
  refine ⟨F,Y,R,h,?_⟩
  filter_upwards [hc,hx] with z hc hx
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hx

theorem center [NormedSpace ℝ H] [CompleteSpace H]
    (h : HasSeries W π ρ p X a b r) (hp : 2 ≤ p) (hm : AEStronglyMeasurable X ν) :
    HasSeries W π ρ p (fun z => X z - ∫ y, X y ∂ν) (2*a) (2*b) (2*r) := by
  obtain ⟨F,Y,R,h,hx⟩ := h
  have hh := (moment_mean (by linarith : 1 ≤ p) h.measured h.positive (h.power hp)).1
  have hi : Integrable (fun z => F (project W z)) ν :=
    ((project_law W).integrable_comp hh.1).mpr hh
  have hi' := hi.mono' hm hx
  have he : ‖∫ z, X z ∂ν‖ ≤ ∫ x, F x ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi'.norm hi hx).trans_eq ?_)
    unfold tapeLaw
    rw [integral_map (project_meas W).aemeasurable h.measured.aestronglyMeasurable]
  refine ⟨_,_,_,h.plus hp,?_⟩
  filter_upwards [hx] with z hz
  exact (norm_sub_le _ _).trans (add_le_add hz he)

theorem conditional [InnerProductSpace ℝ H] [CompleteSpace H]
    (h : HasSeries W π ρ p X a b r) (hp : 2 ≤ p) (hm : AEStronglyMeasurable X ν)
    (U : Reveal) :
    HasSeries W π ρ p ((ν)[X | U.info (project W)]) a b r := by
  obtain ⟨F,Y,R,h,hx⟩ := h
  have hh := (moment_mean (by linarith : 1 ≤ p) h.measured h.positive (h.power hp)).1
  have hi : Integrable (fun z => F (project W z)) ν :=
    ((project_law W).integrable_comp hh.1).mpr hh
  have hi' := hi.mono' hm hx
  have hl : U.info (project W) ≤ (inferInstance : MeasurableSpace (ℕ → Ω)) := (U.front_meas.comp (project_meas W)).comap_le
  have hs := square hp h.measured h.positive (h.power hp)
  have he : Integrable (fun z => ‖F ((U.refresh W).act z)‖^2) ((μ).prod μ) :=
    ((U.refresh W).law.integrable_comp hs.1).mpr hs
  refine ⟨_,_,_,h.smooth hp (U.refresh W),?_⟩
  filter_upwards [cond_hilbert hl hi' hi hx,U.condition (project_law W) h.measured hh,
    (project_law W).quasiMeasurePreserving.ae he.prod_right_ae] with z h₁ h₂ h₃
  exact (h₁.trans h₂.ge).trans ((Real.le_norm_self _).trans
    (abs_average (F := fun u => F (U.splice (project W z,u))) h₃))

theorem rare (h : HasSeries W π ρ p X a b r) (hp : 2 ≤ p)
    {E : Set (ℕ → Ω)} {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hE : MeasurableSet E)
    (hm : Measurable (fun z => ‖X z‖))
    (he : ∀ u, (ν).real {z | δ < ((ν)[E.indicator (fun _ => (1:ℝ)) |
      (rawInfo W (Metric.closedBall u ρ)).space]) z} ≤ ε) :
    moment ν p (E.indicator (fun z => ‖X z‖)) ≤ δ^(1/p)*a + ε^(1/(2*p))*b + r := by
  obtain ⟨_,_,_,h,hx⟩ := h
  exact h.rare hp hδ hε hE hm hx he

#print axioms conditional
#print axioms center
#print axioms rare
end HasSeries
end Critical.Majorant