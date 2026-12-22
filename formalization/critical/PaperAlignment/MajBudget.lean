import PaperAlignment.MajBall

/-! The paper's integral budgets. No uniform in λ bound or common center.
The integrating measure can have infinite total mass. -/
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


structure Decomposition (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (π : Measure Λ) (ρ p : ℝ) (X : (ℕ → Ω) → H) (a b r : ℝ)
    (Y : Λ → Pieces.Tape → ℝ) (R : Pieces.Tape → ℝ) : Prop where
  joint : Measurable (Function.uncurry Y)
  nonneg : ∀ t x, 0 ≤ Y t x
  ball : ∀ t, ∃ u d, 0 ≤ d ∧ d ≤ ρ ∧ Measurable[ballInfo (Metric.closedBall u d)] (Y t)
  first : ∀ t, Integrable (fun x => Y t x ^ p) (tapeLaw W)
  second : ∀ t, Integrable (fun x => Y t x ^ (2*p)) (tapeLaw W)
  error : Measurable R
  error_nn : ∀ x, 0 ≤ R x
  error_int : Integrable (fun x => R x ^ p) (tapeLaw W)
  int_a : Integrable (fun t => moment (tapeLaw W) p (Y t)) π
  int_b : Integrable (fun t => moment (tapeLaw W) (2*p) (Y t)) π
  bound_a : (∫ t, moment (tapeLaw W) p (Y t) ∂π) ≤ a
  bound_b : (∫ t, moment (tapeLaw W) (2*p) (Y t) ∂π) ≤ b
  bound_r : moment (tapeLaw W) p R ≤ r

  major : ∀ᵐ z ∂(Seed.product P : Measure (ℕ → Ω)),
    ‖X z‖ ≤ (∫ t, Y t (project W z) ∂π) + R (project W z)

theorem Decomposition.series (h : Decomposition W π ρ p X a b r Y R) :
    HasSeries W π ρ p X a b r := by
  let G (x : Pieces.Tape) := (∫ t, Y t x ∂π) + R x
  have hm : Measurable G :=
    h.joint.stronglyMeasurable.integral_prod_left'.measurable.add h.error
  refine ⟨G,Y,R,?_,h.major⟩
  refine ⟨hm,fun x => add_nonneg (integral_nonneg (fun t => h.nonneg t x)) (h.error_nn x),
    h.joint,h.nonneg,?_,h.first,h.second,h.error,h.error_nn,h.error_int,h.int_a,h.int_b,
    h.bound_a,h.bound_b,h.bound_r,.of_forall fun _ => le_rfl⟩
  intro t
  obtain ⟨u,d,_,hd,ht⟩ := h.ball t
  exact ⟨u,local_of_ball ht (Metric.closedBall_subset_closedBall hd)⟩

theorem paper_iff (hρ : 0 ≤ ρ) :
    HasSeries W π ρ p X a b r ↔ ∃ Y R, Decomposition W π ρ p X a b r Y R := by
  constructor
  · rintro ⟨G,Y,R,h,hx⟩
    refine ⟨Y,R,h.joint,h.nonneg,?_,h.first,h.second,h.error,h.error_nn,h.error_int,h.int_a,
      h.int_b,h.bound_a,h.bound_b,h.bound_r,?_⟩
    · intro t
      obtain ⟨u,hu⟩ := h.ball t
      exact ⟨u,ρ,hρ,le_rfl,ball_of_local hu (h.joint.comp measurable_prodMk_left)⟩
    · filter_upwards [hx,(project_law W).quasiMeasurePreserving.ae h.major] with z h₁ h₂
      exact h₁.trans h₂
  · rintro ⟨Y,R,h⟩
    exact h.series

#print axioms paper_iff
end Critical.Majorant
