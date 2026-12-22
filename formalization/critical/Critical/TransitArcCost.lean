import Critical.TransitArcLowPass
import Critical.ClockLocalAverage
import Critical.MeterResponseCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcAccountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow
namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

variable (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum t₀ 0
variable {X : ℝ} (b : s.Account X) {k : Grid 4} {F : (ℕ → Ω) → ℝ}

open LinearFlow.Meter

private theorem arc_frequency {k : Grid 4} (hk : lowProbe k) : massiveFrequency 1 k ≤ 129 := by
  rcases hk with rfl | ⟨i,j,hk|hk⟩
  · have hh : massiveFrequency 1 0 = 1 := by simp [massiveFrequency,periodicFrequency,squareSum]
    rw [hh]
    norm_num
  · rw [hk]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]
  · have hi (d : Grid 4) : massiveFrequency 1 (-d) = massiveFrequency 1 d := by
      simp only [massiveFrequency,frequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
        Int.cast_neg,mul_neg,neg_mul,neg_sq]
    rw [hk,hi]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]


include b in
theorem harmonic_reference (ha : -A ≤ y) (hk : lowProbe k) : |α₀ k| ≤ X^2 := by
  have ht := RealAxis.HeatSymbol.time_pos (-y)
  have he : t₀⁻¹ ≤ X := by
    rw [b.ambient,RealAxis.HeatSymbol.time,neg_neg,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    push_cast
    linarith only [ha]
  have hx : ‖(0:Coordinates.Kinetic)‖ ≤ 1/8 := by norm_num
  have h₁ : refSymbol 0 k ≤ 3/2*massiveFrequency 1 k := (cube (0,0,0) hx).upper k
  have h₂ : refShift t₀ 0 k ≤ X := (correctionSymbol_le_inv_time ht (refSymbol_pos hx k)).trans he
  rw [abs_of_pos (refSum_pos ht hx k),refSum]
  nlinarith only [h₁,h₂,arc_frequency hk,b.large]

include b in
theorem harmonic_inverse (g : s.Room u) (ht : t₀ ≤ β/2) (z : ℕ → Ω) :
    ‖(c₀).fixedG z - (g.contact p.bound p.arc).fixedG z‖ ≤
      X^5*(Real.exp (historyExponent m*A) * charge X h g z) := by
  let F := Real.exp (historyExponent m*A) * charge X h g z
  have hc := covers_dist b h g z
  have hf : charge X h g z ≤ F := le_mul_of_one_le_left (dist_nonneg.trans hc)
    (Real.one_le_exp_iff.mpr (mul_nonneg (historyExponent_nonneg m) s.pos.le))
  have h₀ := (dist_nonneg.trans hc).trans hf
  let j := s.grid.firstFace y
  have h₁ : ∀ i k, |h.data.G i k - g.data.G i k| ≤ F :=
    fun i k => (h.matrix_dist g i k).trans (hc.trans hf)
  have h₂ : ‖(h.stage j).V (restore W z) - (g.stage j).V (restore W z)‖ ≤ F :=
    history_exp h g z p.bound (covers_matrix b h g z) (covers_field b h g z)
  have ha := (h.contact p.bound p.arc).fixed_spec h.near q.short z
  have hb := (g.contact p.bound p.arc).fixed_spec g.near q.short z
  have hT := (div_le_one (half_pos q.beta)).mpr ht
  have hd := VaryMatrix.inverse_compare (d := h.stage j) (e := g.stage j)
    (a := Screen.iso) (b := Screen.iso) (s := -y)
    h.cube g.cube (h.kinetic_stage j) (g.kinetic_stage j) h₀ h₁ h₂ (g.bounded p.bound _)
    (.inl rfl) ha.1 hb.1 (ha.2.trans hT) (hb.2.trans hT)
  refine hd.trans (mul_le_mul_of_nonneg_right ?_ h₀)
  rw [one_mul,mul_one]
  rw [pow_succ X 4]
  linarith only [b.spread,one_le_pow₀ b.one (n:=4),
    mul_le_mul_of_nonneg_right b.large (pow_nonneg b.pos.le 4)]

end Shot
end Gauge
end Critical.Shield.Method.Vary
