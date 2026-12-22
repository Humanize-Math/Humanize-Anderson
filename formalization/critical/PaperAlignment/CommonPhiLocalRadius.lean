import PaperAlignment.CommonPhiLocalDecision
import PaperAlignment.CommonPhiLocalScaled

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalRadiusFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix


open PhiPlane Micro

open LocalSeed
variable {j : ℕ} {D T : ℝ}

def detectionSpan (m : Method q.setup) (T : ℝ) :=
  (m.width.B + m.C + 1) * Real.sqrt T

theorem span_nonneg (m : Method q.setup) (T : ℝ) : 0 ≤ detectionSpan m T := by
  have hc := m.size
  have hb : 0 ≤ m.width.B := le_trans (by norm_num) m.width.wide
  unfold detectionSpan
  positivity

theorem detect_range {x y w : UnitTorus} {t : ℝ} (ht : t ≤ T*i.ε^2)
    (hn : 1 ≤ n) (hxy : dist x y ≤ Real.sqrt t)
    (hw : w ∈ testing (m.width.B*Real.sqrt t) y ∪ testing (m.C*(⌊n⌋₊:ℝ)*Real.sqrt t) y) :
    dist w x ≤ detectionSpan m T*n*i.ε := by
  have hc := m.size
  have hb : 0 ≤ m.width.B := le_trans (by norm_num) m.width.wide
  have he := i.positive
  have hn' := zero_le_one.trans hn
  have hw' : dist w y ≤ (m.width.B + m.C)*n*Real.sqrt t := by
    rcases hw with hw|hw
    · exact (Metric.mem_closedBall.mp hw).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right hc.le).trans (le_mul_of_one_le_right (by positivity) hn))
        (Real.sqrt_nonneg _))
    exact (Metric.mem_closedBall.mp hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left hb) (Nat.floor_le hn') (by positivity) (by positivity))
      (Real.sqrt_nonneg _))
  have hs : Real.sqrt t ≤ Real.sqrt T * i.ε := by
    have hh := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq he.le] at hh
  rw [dist_comm x y] at hxy
  refine (dist_triangle w y x).trans ((add_le_add hw' hxy).trans ?_)
  refine le_trans (b:=(m.width.B+m.C+1)*n*Real.sqrt t) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg t)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by unfold detectionSpan; ring)

theorem local_active (hg : ∀ l k, M' l k = M' k l)
    (b : Bank) (hb : m.probes = b.tests) (hH : 4 ≤ m.H) (hδ : 6*(10*q.setup.δ) ≤ 1/4)
    (hD : 0 ≤ D) (hB : D ≤ B) (hC : |c-1| ≤ D/i.ε^2)
    (hT : T*(D+D) ≤ 1/4) (ht : a.grid.t (j+1) ≤ T*i.ε^2) (x : UnitTorus) :
    {z | (η₀).mask j (restore W z) x ≠ 0} ⊆
      hot (Seed.copy W 0) φ i D (detectionSpan m T*n) x := by
  intro z hz
  have hw := Real.sqrt_pos.mpr (a.grid.pos (j+1))
  obtain ⟨y,hxy,hy⟩ := ((η₀).node j).active m.d hw (m.input W a.grid ⌊n⌋₊ j) (restore W z) x hz
  by_contra hf
  apply hy
  refine u.local_decision hg b hb hH hδ hD hB hC hT ht z y ?_
  intro w hw'
  exact le_of_not_gt fun h => hf ⟨w,detect_range ht (by linarith only [a.large]) hxy hw',h⟩

end AnchorSite
end Critical.Shield.Prescribed
