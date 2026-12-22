import Critical.TransitArcVisitSigned
import Critical.MeterPhysicalConvex

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance visitBlendFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent

namespace Gauge
open TwoLoop.Physical TwoLoop.Return LinearFlow
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Shot
variable (p : s.Shot y) (h : s.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (s.grid.firstFace y)
open Lens Lens.Annular LinearFlow.Meter


open Trajectory (direction)

def harmonicRow (k : Grid 4) (z : ℕ → Ω) : Input →ₗ[ℝ] ℝ :=
  let f := Pin.enter (c₀) z (torusOperatorMode 1 k)
  ((refSum t₀ 0 k)^2*(c₀).base^2) •
    ((Annular.entry f).toLinearMap.comp (p.tangentMap h z))

theorem harmonicRow_eq (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (k : Grid 4) :
    ∀ᵐ z ∂(ν₀).restrict (E₀), p.harmonicRow h k z v = p.harmonicJet h v k z := by
  filter_upwards [p.tangentMap_eq h hw v] with z hz
  let f := Pin.enter (c₀) z (torusOperatorMode 1 k)
  change _ * (⟪f,p.tangentMap h z v f⟫_ℂ).re = _
  rw [hz,harmonicJet,p.harmonic_response,← inner_conj_symm,Complex.conj_re]

theorem harmonic_integral_blend {u v : Input} {a b : ℝ} (k : Grid 4)
    (hw : ∀ᶠ x in 𝓝 w, s.Room x) {F : (ℕ → Ω) → ℝ}
    (hu : IntegrableOn (fun z => F z*p.harmonicJet h u k z) (E₀) ν₀)
    (hv : IntegrableOn (fun z => F z*p.harmonicJet h v k z) (E₀) ν₀) :
    (∫ z in (E₀), F z*p.harmonicJet h (a • u+b • v) k z ∂ν₀) =
      a * (∫ z in (E₀), F z*p.harmonicJet h u k z ∂ν₀) +
      b * (∫ z in (E₀), F z*p.harmonicJet h v k z ∂ν₀) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hu.const_mul a) (hv.const_mul b)]
  apply integral_congr_ae
  filter_upwards [p.harmonicRow_eq h hw u k,p.harmonicRow_eq h hw v k,
    p.harmonicRow_eq h hw (a • u+b • v) k] with z hu' hv' hab
  rw [← hab,← hu',← hv',map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

private theorem abs_averaged {x y a b ε : ℝ} (hx : |x| ≤ ε) (hy : |y| ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    |a*x + b*y| ≤ ε := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,he,one_mul])

theorem harmonic_convex {X : ℝ} (g : s.Account X) (hy : -A ≤ y)
    (ht : t₀ ≤ β/2) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ε : ℝ) :
    Convex ℝ {e : State | ‖direction e‖ ≤ Real.exp (10*A) ∧
      p.HarmonicSigned h (direction e) ε} := by
  rintro u ⟨hu,hu',x,hx⟩ v ⟨hv,hv',y',hy'⟩ a b ha hb he
  have hh : a • direction u + b • direction v = direction (a • u + b • v) := by
    ext <;> simp [direction,he]
  simp only [Set.mem_setOf_eq,← hh]
  rw [← visit_time] at ht
  refine ⟨?_,?_,a*x+b*y',?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul,he,one_mul])
  · have iu := (p.harmonic_moment h g hy ht hw hu (.inl rfl)
      (p.harmonicFluctuation_meas w) (p.fluctuation_price g hy ht)).square.1
    have iv := (p.harmonic_moment h g hy ht hw hv (.inl rfl)
      (p.harmonicFluctuation_meas w) (p.fluctuation_price g hy ht)).square.1
    rw [harmonicMixed,p.harmonic_integral_blend h 0 hw iu iv]
    exact abs_averaged hu' hv' ha hb he
  · intro k hk
    have iu := (p.harmonic_moment h g hy ht hw hu hk (F:=fun _ => 1)
      measurable_const (fun _ => by rw [abs_one]; exact one_le_pow₀ g.one)).square.1
    have iv := (p.harmonic_moment h g hy ht hw hv hk (F:=fun _ => 1)
      measurable_const (fun _ => by rw [abs_one]; exact one_le_pow₀ g.one)).square.1
    have hvv := p.harmonic_integral_blend h (a:=a) (b:=b) k hw iu iv
    simp only [one_mul] at hvv
    rw [harmonicMean,hvv]
    refine le_trans (le_of_eq ?_) (abs_averaged (hx k hk) (hy' k hk) ha hb he)
    unfold harmonicMean
    congr 1
    ring

end Shot


end Gauge
end Critical.Shield.Method.Vary
