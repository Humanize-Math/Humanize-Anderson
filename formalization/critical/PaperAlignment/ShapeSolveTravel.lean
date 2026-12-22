import PaperAlignment.ShapeSolveCoord
import Critical.TangentFlowSpacePairTrial
import Critical.TangentFlowSpaceAllFaces

/-! The common support bounds are those in the definition of segment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveTravelOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 925000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Tangent.Cylindrical Room Channel
open scoped ContinuousMap ScoreNoise
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)



open Tangent.Cylindrical.Local
open LinearFlow.Meter Lens.Annular
variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual
local instance solveTravelSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveTravelBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
theorem shape_travel_all (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {r₀ : Shape} {s : Gauge W (segment φ ψ r₀.val r₀.property) m B A} {w : Input} {j : ℕ}
      (h : s.Room w), A/2 ≤ -w.1 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I),
        ∀ {l : ℕ}, ∀ (hl : l ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc l),
          ∃ b : Shot.MotionData s (d.response l),
            b.Transports (h.contact hl hy).G ∧ b.Transports (h.contact hl hy).fixedG := by
  filter_upwards [eventually_ge_atTop (1:ℝ),shape_coord_small (W:=W) (B:=B) φ ψ m] with A ha hg
  intro r₀ s w j h he Γ I _ d l hl y hy
  obtain ⟨r⟩ := d.swirls_all ha l
  let c := h.contact hl hy
  have hh := hg h he (j+1) l hl
  change ∃ b : Shot.MotionData s (h.jointResponse (coord (j+1)) d.perturb (d.offset : Measure Γ) l),
    b.Transports c.G ∧ b.Transports c.fixedG
  rw [← r.response hl hh]
  let b := r.actual hl hh
  have hs : c.S ≤ 1 := h.observation_time hl hy
  have hb := q.beta
  have e : s.potentialAt l w = c.b.V := funext (h.potential l)
  have hv : StronglyMeasurable (s.potentialAt l w) := s.potential_meas l w
  refine ⟨b.motion,?_,?_⟩
  · have hc : Elliptic (s.potentialAt l w) c.G (c.S/β) := e.symm ▸ model c
    refine b.charge hv hc (div_nonneg c.positive.le hb.le) ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hb,one_mul]
    exact (mul_le_of_le_one_left (half_pos hb).le hs).trans (half_le_self hb.le)
  · have hc : Elliptic (s.potentialAt l w) c.fixedG (c.S/(β/2)) :=
      e.symm ▸ Lens.Annular.reference c h.near q.short
    refine b.charge hv hc (div_nonneg c.positive.le (half_pos hb).le) ?_
    rw [div_mul_cancel₀ _ (half_pos hb).ne']
    exact hs

theorem shape_crossing (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {r₀ : Shape} {s : Gauge W (segment φ ψ r₀.val r₀.property) m B A} {w : Input} {j : ℕ}
      (h : s.Room w), A/2 ≤ -w.1 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I),
        ∀ {l : ℕ}, ∀ (hl : l < s.grid.k),
        let a := h.contact hl.le (s.grid.arc_right l)
        let a' := h.contact hl (s.grid.arc_left (l+1))
        StationaryDerivative ν₀ (fun z => (a.G z,a'.G z))
          (fun z => (Shot.MotionData.sandwich (a.G z) (d.response l z),
                     Shot.MotionData.sandwich (a'.G z) (d.response (l+1) z))) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),shape_coord_small (W:=W) (B:=B) φ ψ m] with A ha hg
  intro r₀ s w j h he Γ I _ d l hl
  obtain ⟨r⟩ := d.swirls_all ha (l+1)
  intro a a' G D C hG hD
  exact r.along (Nat.le_succ l) hl (s.grid.arc_right l) (s.grid.arc_left (l+1)) (hg h he _) hG hD

end ShapeGauges
end Critical.Shield.Method.Vary
