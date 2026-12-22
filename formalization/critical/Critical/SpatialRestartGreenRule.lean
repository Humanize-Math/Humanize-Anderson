import Critical.SpatialRestartGreenPressure
import Critical.SpatialRestartGreenEnvelope
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenRuleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Alarm.OffBall.Source Tangent.Even
open Spatial (shortCost shortCost_pos)

structure Scheme (β B : ℝ) where
  L : ℝ
  κ : ℝ
  D : ℝ
  k : ℝ
  C : ℝ
  lower : 1 ≤ L
  positive : 0 < κ
  cost : 0 ≤ C
  shape : ∀ {w : ℝ}, 0 < w → Arc.Convolution w C
  scale : 0 ≤ k ∧ k^2 ≤ 1
  gauge : ∀ x : UnitTorus, ∀ {r : ℝ}, 0 < r → Decay.Gauge (Decay.radial x r κ) (k/r)
  profile : ∀ {Y : Type} [MeasurableSpace Y]
    (a b : Contact Y β) {G : KineticMatrix} (hG : matrixCube G (1/8)),
    a.a = matrixHeat G hG → b.a = a.a →
    Alarm.Thermal.Slender (-a.s) → 4*b.S ≤ a.S →
    Spatial.Smooth (Real.exp (-a.s)) κ D ∧
    ∀ (z : Y), Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B →
    ∀ x : UnitTorus, RoomLeg a b z x (Real.exp (-a.s)) κ L

theorem scheme {B : ℝ} (hd : 0 < β) (hB : 0 ≤ B) : Nonempty (Scheme β B) := by
  obtain ⟨A,hA,hg⟩ := Decay.exists_gauge
  obtain ⟨C,hC,hc⟩ := Arc.convolution
  have he : 0 < A+1 := by positivity
  obtain ⟨D,k,L,hk,hk',hL,hf⟩ := envelope hd hB (one_div_pos.mpr he)
  have hlo : A*k ≤ 1 := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hk.le).trans ((le_div_iff₀' he).mp hk')
  exact ⟨⟨L,k,D,A*k,C,hL,hk,hC,hc,
    ⟨by positivity,pow_le_one₀ (by positivity) hlo⟩,fun x _ hx => hg x hx hk.le,hf⟩⟩

namespace Scheme
variable {B : ℝ} (q : Scheme β B)

def price := shortCost * Real.sqrt (q.C*radialCost q.positive)
theorem price_nn : 0 ≤ q.price := mul_nonneg shortCost_pos.le (Real.sqrt_nonneg _)

theorem pressure_estimate (a b : Contact Y β)
    {μ : Measure Y} [IsFiniteMeasure μ] {w : ℝ} {p : ℕ}
    (hw : 0 < w) (hb : b.S = w^2) (x : UnitTorus)
    (hu : Real.exp (-a.s) ≤ 1) (hl : b.S ≤ a.S)
    (hp : p ≠ 0) (hD : 0 ≤ D)
    (hv : ∀ u : PT, Bound μ (2*p) (fun z => physicalHeatSmoothedKernel (cold b) (b.field z) u)
      (Arc.weight w u.1 u.2 * (D/w^6))) :
    Bound μ (2*p) (fun z => pressure b z x (Real.exp (-a.s)) q.κ)
      (q.price * (a.S/b.S)*D) := by
  have hr := Real.exp_pos (-a.s)
  refine pressure_bound b hw hb x hr hu q.positive (q.gauge x hr)
    ?_ q.cost (q.shape hw) hp hD hv
  have h₀ : a.S = Real.exp (-a.s)^2 := rfl
  calc
    _ ≤ a.S/32 * (4*(q.k/Real.exp (-a.s)))^2 := by gcongr
    _ = q.k^2/2 := by rw [h₀]; field_simp; ring
    _ ≤ 1 := by linarith only [q.scale.2]

theorem drift_bound {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : a.a = matrixHeat G hG) (he : a.b.ref.D = b.b.ref.D)
    (h : a.a = b.a) (hs : Alarm.Thermal.Slender (-a.s)) (hl : 4*b.S ≤ a.S)
    (z : Y) (hz : Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B)
    (T : Op) (p : PT) {P E : ℝ} (hP : 0 ≤ P) (hE : E ≤ 1) (hE₀ : 0 ≤ E)
    (hq : ∀ x ∈ ({p.1,p.2} : Set UnitTorus), Small a b z x (Real.exp (-a.s)) q.κ q.L P E) :
    ‖Reading.drift a b z T p‖ ≤ (a.S/b.S)^3 * q.L^2 *
      (2*Real.sqrt (2*(4*a.S/b.S*(3*P)))*heated b T p (Real.exp (-a.s)) q.κ + 3*E*(b.S*‖T‖)) := by
  obtain ⟨hc,hm⟩ := q.profile a b hG ha h.symm hs hl
  have hu : b.S ≤ a.S := by linarith only [hl,b.positive]
  exact compare hG (h.symm.trans ha) (Real.exp_pos _) hs.1 q.positive hu hc he h hu z T p
    hP hE hE₀ (fun x _ => hm z hz x) hq

end Scheme

end Critical.Shield.Method.Vary.Gauge.Board.Green
