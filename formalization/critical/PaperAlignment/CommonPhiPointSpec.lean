import PaperAlignment.CommonPhiPointRate

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPointSpecFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}


open Method Alarm
open Tangent.Match Lifts
namespace FrozenMatrix
variable {Q : ℝ} {M' : KineticMatrix}

local notation "Args" => (ℝ × State) × MatrixData
variable {c : ℝ} {M D : KineticMatrix}

variable {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

/-- The monitor really is computed on the screened sample, with a damped
resolvent on the physical Hilbert space and the bounded single test h. -/
theorem observation_formula (hp : chart L c Q M D ∈ MovingCap.admissible a)
    (hσ : 0 < σ) (f : UnitTorusL2) :
    let d := (MovingCap.plane (a:=a) ⟨chart L c Q M D,hp⟩).exposure hj hs
    let V := d.model.atDamping σ
    (∀ y, IsDomainInverse (RealAxis.damp (d.model.A y) (Complex.I*(σ:ℂ))) (V y)) ∧
    observation hj hs σ f L c Q M D =
      ∫ y, ((1 - Complex.I * ⟪f,V y f⟫_ℂ)⁻¹).re ∂(Seed.product P : Measure (ℕ → Ω)) := by
  intro d V
  refine ⟨d.model.atDamping_spec _ hσ,?_⟩
  rw [observation,MovingCap.monitor,dif_pos hp]
  exact d.average_eq f (Seed.product P) σ

/-- A single velocity independent of f. Its components are in (c,q,G)
coordinates. The reference D stays fixed even for nonzero steps. -/
def PointTest (θ C E : ℝ) (d : ℕ) (L c Q : ℝ) (M D : KineticMatrix) : Prop :=
  chart L c Q M D ∈ MovingCap.admissible a ∧
  ∃ (dc dq : ℝ) (H : KineticMatrix),
    (∀ i k, H i k = H k i) ∧
    |dc| * Tangent.Radii.radius n n θ 0 ^ 2 ≤ 2*n ∧
    |dq + coefficient D * Q^2| ≤ Tangent.cost C*Q^2*n^(-1/200:ℝ) ∧
    (∀ i k, |H i k| ≤ 184*(1+C)*Q*n^(-1/200:ℝ)) ∧
    (∀ᶠ h : ℝ in 𝓝 0,
      chart (L+h) (c+h*dc) (Q+h*dq) (M+h • H) D ∈ MovingCap.admissible a) ∧
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      limsup (fun h : ℝ =>
        ‖observation hj hs ((n^d)⁻¹) f (L+h) (c+h*dc) (Q+h*dq) (M+h • H) D -
          observation hj hs ((n^d)⁻¹) f L c Q M D‖ / |h|) (𝓝[≠] 0) ≤ 3*Real.exp (-n/10)

theorem point_of_direction {θ C E : ℝ} {d : ℕ} (hL : 0 < L) (hQ : 0 < Q)
    (p : AnchorSite a (cutoff hL hQ) (center (cutoff hL hQ) c M) D)
    (hD : matrixCube D (1/128)) (hd : ∀ l k, D l k = D k l)
    (h : p.MovingDirection C θ E d) :
    PointTest p.index p.arc θ C E d L c Q M D := by
  obtain ⟨v,hc,hq,hm,hf⟩ := h
  have hp := (p.coordinates_physical hD hd rfl 1 1).1
  rw [chart_eq] at hp
  refine ⟨hp,v.1,v.2.1,velocityMatrix v,velocity_matrix_symm v,hc,?_,?_,
    varies_inside hp v,?_⟩
  · simpa only [center,coupling_eq,Real.sq_sqrt hQ.le] using hq
  · intro l k
    exact (velocity_matrix_le v l k).trans (by
      simpa only [center,coupling_eq,Real.sq_sqrt hQ.le] using hm)
  · intro f he
    have hh := hf f he
    rw [chart_eq] at hh
    exact point_rate p.index p.arc hh

end FrozenMatrix
end Critical.Shield.Prescribed
