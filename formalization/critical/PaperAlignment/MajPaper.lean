import PaperAlignment.MajBudget

/-! One ball per summand, with the original integral representation on both sides. -/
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

open Critical.Tangent.Cylindrical Critical.Tangent.Turn
open scoped ScoreNoise ContinuousMap


variable {H : Type*} [NormedAddCommGroup H] {X : (ℕ → Ω) → H}

def Costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (π : Measure Λ) (ρ p : ℝ) (X : (ℕ → Ω) → H) (a b r : ℝ) : Prop :=
  ∃ Y R, Decomposition W π ρ p X a b r Y R

theorem one_ball [InnerProductSpace ℝ H] [CompleteSpace H]
    (hp : 2 ≤ p) (hρ : 0 < ρ) (h : Costs W π ρ p X a b r)
    (hx : AEStronglyMeasurable X ν) :
    (∀ U : Reveal, Costs W π ρ p ((ν)[X | U.info (project W)]) a b r) ∧
    (∀ c : (ℕ → Ω) → ℝ, (∀ᵐ z ∂ν, ‖c z‖ ≤ 1) →
      Costs W π ρ p (fun z => c z • X z) a b r) ∧
    Costs W π ρ p (fun z => X z - ∫ y, X y ∂ν) (2*a) (2*b) (2*r) := by
  have hh := (paper_iff hρ.le).mpr h
  exact ⟨fun U => (paper_iff hρ.le).mp (hh.conditional hp hx U),
    fun _ hc => (paper_iff hρ.le).mp (hh.multiply hc),
    (paper_iff hρ.le).mp (hh.center hp hx)⟩

theorem one_ball_mehler {Z : Pieces.Tape → H}
    (hp : 2 ≤ p) (hρ : 0 < ρ) (h : Costs W π ρ p (fun z => Z (project W z)) a b r)
    (hm : Measurable (fun x => ‖Z x‖)) (t : ℝ) :
    Costs W π ρ p
      (fun z => Real.sqrt (∫ d, ‖Z (roll t (project W z,d))‖^2 ∂μ)) a b r :=
  (paper_iff hρ.le).mp (((paper_iff hρ.le).mpr h).mehler hp hm t)

theorem one_ball_event (hp : 2 ≤ p) (hρ : 0 < ρ) (h : Costs W π ρ p X a b r)
    {E : Set (ℕ → Ω)} {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hE : MeasurableSet E)
    (hm : Measurable (fun z => ‖X z‖))
    (he : ∀ u d, 0 ≤ d → d ≤ ρ →
      (ν).real {z | δ < ((ν)[E.indicator (fun _ => (1:ℝ)) |
        (rawInfo W (Metric.closedBall u d)).space]) z} ≤ ε) :
    moment ν p (E.indicator (fun z => ‖X z‖)) ≤ δ^(1/p)*a + ε^(1/(2*p))*b + r :=
  ((paper_iff hρ.le).mpr h).rare hp hδ hε hE hm (fun u => he u ρ hρ.le le_rfl)

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω] {n : ℕ}

theorem one_ball_primitive (hp : 2 ≤ p) (hρ : 0 < ρ)
    (j : Fin n → Channel) (l : RealTorusL2 →ₗᵢ[ℝ] Channel.Directions n)
    {G : Raw.Tape j → ℝ} (hg : Measurable G)
    (h : Costs W π ρ p (fun z => G (Raw.localField W j l z)) a b r) :
    Costs W π ρ p (Raw.primitive W j l G)
      ((Real.pi/2)*a) ((Real.pi/2)*b) ((Real.pi/2)*r) :=
  (paper_iff hρ.le).mp (HasSeries.primitive hp j l hg ((paper_iff hρ.le).mpr h))

#print axioms one_ball
#print axioms one_ball_event
#print axioms one_ball_primitive
end Critical.Majorant
