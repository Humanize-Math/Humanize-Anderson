import PaperAlignment.CommonPhiPriorFinite
import PaperAlignment.CommonPhiCover

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J : ℝ} {M : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

/-- The finite detector supplied by compactness, uniform in the sample
space, matrix, physical scale, layer and observation center. -/
def UpperCover (q : Plan β) (m : Method q.setup) (J : ℝ) (M : ℕ) (ha : 0 < α)
    (l : Direct.List) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ b : Shadow.Frame (10*q.setup.δ) q.setup.g (energyLimit q), (M:ℝ) ≤ b.w.L →
    b.w.width ≤ m.width.B*Real.sqrt b.w.t → b.w.width ≤ b.w.radius →
    b.w.probes = m.probes (Real.sqrt b.w.t) → Selection.scoreAt b.w b.p.y ≤ 2*m.H →
    ∃ i ≤ M, ∃ j ≤ M, j+1 ≤ b.j ∧
      E i j + 1/((M:ℝ)+1) < Shadow.excess (b.earlier j) ha.le J (Shadow.weight (10*q.setup.δ) m.H J) (l.probe i).asLp

theorem upper_cover (q : Plan β) (m : Method q.setup) (hB : 0 ≤ m.width.B)
    (d : Direct.List) (hJ : 1 ≤ J) (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (E : ℕ → ℕ → ℝ)
    (small : ∀ i, Tendsto (E i) atTop (𝓝 0)) :
    ∀ᶠ M : ℕ in atTop, UpperCover q (Selection.method hB d M m) J M ha l E :=
  Shadow.Frame.upper_finite (energyLimit q) hB d (mul_pos (by norm_num) q.setup.pos) q.setup.ratio
    hJ m.pos.le hδ ha l E small

theorem upper_covered (hc : UpperCover q m J M ha l E)
    (hn : (M:ℝ)/β ≤ n) (hw : m.width.B/m.C+1 ≤ n)
    (i : Fin (a.grid.tiles j).n) (hf : z ∈ h.localFailure j i) :
    ∃ r ≤ M, ∃ u ≤ M, u+1 ≤ j ∧
      E r u + 1/((M:ℝ)+1) < Shadow.excess (h.earlier hj i z u) ha.le J (Shadow.weight (10*q.setup.δ) m.H J) (l.probe r).asLp := by
  obtain ⟨p,hp,hs⟩ := h.witness z i hf
  have he : m.width.B ≤ m.C * (⌊n⌋₊:ℝ) := by
    rw [mul_comm m.C,←div_le_iff₀ m.size]
    linarith only [hw,Nat.lt_floor_add_one n]
  exact hc (h.frame hj i z p hp) (h.period hj z i hn) le_rfl
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)) rfl hs

/-- The measured response is a single quadratic form for every probe.
It uses one fixed coefficient, independent of the test or location. -/
def probeExcess {α : ℝ} (ha : 0 < α) (J : ℝ) (l : Direct.List)
    (hj : j < a.grid.k) (i : Fin (a.grid.tiles j).n) (r u : ℕ) (z : Space Ω) : ℝ :=
  let f := (l.probe r).asLp
  let x := h.earlier hj i z u
  let y := x.heat ha.le f
  x.s * (⟪y,x.p.effective y⟫_ℂ).re +
    (10*q.setup.δ) * Shadow.weight (10*q.setup.δ) m.H J * (‖x.p.state y‖^2 - J*‖f‖^2)

def EarlierUpper (k : ℕ) (D J : ℝ) (M : ℕ) (ha : 0 < α)
    (l : Direct.List) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n,
    ∀ r ≤ M, ∀ u ≤ M, u+1 ≤ j →
      (Q₀).real {z | E r u + 1/((M:ℝ)+1) < h.probeExcess ha J l hj i r u z} ≤
        Real.exp (-(D+14)*n)

end PhiPlane
end Critical.Shield.Prescribed
