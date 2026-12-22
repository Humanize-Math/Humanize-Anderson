import PaperAlignment.SecantAcrossBudget

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantAcrossErrorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



open Reset

variable {q' : Plan β} {m' : Method q'.setup} {v' : Gauge W φ m' B L}
variable [StandardBorelSpace Ω] [Nonempty Ω]
def crossError (v : Gauge W φ m B L) (v' : Gauge W φ m' B L) (N : ℝ) (p z b : State) :=
  ‖(entries (v'.frozenMatrix N (facePoint L z) b) - entries (v.frozenMatrix N (facePoint L p) b)) -
    (kinetic z-kinetic p)‖ +
    N⁻¹*|(v'.frozenClock N (facePoint L z) b-v.frozenClock N (facePoint L p) b)-(clock z-clock p)|

private theorem secant_join_error {u u₁ u₂ G : Coordinates.Kinetic} {y y₁ y₂ w : ℝ}
    (hn : 2 ≤ N) (hH : 0 ≤ H)
    (h : ‖Secant.normalize N y₁ u₁ - Secant.normalize N y₂ u₂‖ ≤ H) :
    ‖(u₂-u)-G‖ + N⁻¹*|(y₂-y)-w| ≤ ‖(u₁-u)-G‖ + N⁻¹*|(y₁-y)-w| + H := by
  have hp : 0 < N := by linarith only [hn]
  simp only [Secant.normalize,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,←smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hp] at h
  obtain ⟨hy,hu⟩ := max_le_iff.mp h
  have ht := norm_sub_le_norm_sub_add_norm_sub (u₂-u) (u₁-u) G
  rw [sub_sub_sub_cancel_right,norm_sub_rev u₂ u₁] at ht
  have hs := abs_sub_le (y₂-y) (y₁-y) w
  rw [sub_sub_sub_cancel_right,abs_sub_comm y₂ y₁] at hs
  apply le_of_mul_le_mul_left _ hp
  simp only [mul_add,mul_inv_cancel_left₀ hp.ne']
  linarith only [hy,hu,mul_le_mul_of_nonneg_left ht hp.le,hs,mul_le_mul_of_nonneg_right hn hH]

theorem CrossBudget.exchange {q₁ : Plan β} {m₁ : Method q₁.setup} (w : Gauge W φ m₁ B L)
    (h : v.CrossBudget v' N J R ε)
    (hn : 2 ≤ N) (hx : x ∈ v.ReadingDomain N J R ε b) (hz : z ∈ v'.ReadingDomain N J R ε b)
    (hh : x.2 = z.2) (p : State) :
    w.crossError v' N p z b ≤ w.crossError v N p x b + Real.exp (-(2*(1/400))*N) := by
  have he : kinetic x = kinetic z := congrArg Prod.snd hh
  have ht : clock x = clock z := by
    change 2*Real.pi^2/x.2.1^2 * root (kinetic x) = 2*Real.pi^2/z.2.1^2 * root (kinetic z)
    rw [he,hh]
  rw [crossError,crossError,he,ht]
  exact secant_join_error hn (Real.exp_pos _).le (h b x z hx hz hh)

theorem cross_comm (v : Gauge W φ m B L) (v' : Gauge W φ m' B L) (N : ℝ)
    (p z b : State) :
    v.crossError v' N p z b = v'.crossError v N z p b := by
  have he {G : Type} [AddCommGroup G] (a b c d : G) : a-b-(c-d) = -(b-a-(d-c)) := by abel
  unfold crossError
  rw [he,norm_neg,he (v'.frozenClock N (facePoint L z) b),abs_neg]

theorem ChordStrip.replace_point (w : v.ChordStrip J R A T)
    (hz : z ∈ v'.ReadingDomain N J R ε b) :
    ∃ x ∈ v.ReadingDomain N J R ε b, x.2 = z.2 := by
  obtain ⟨c,h⟩ := w.zero_mass hz.1 hz.1
  refine ⟨atChord z z c 0,h.into hz.2.2 hz.2.2 (left_mem_Icc.mpr zero_le_one),?_⟩
  unfold atChord
  rw [Chord.curve_left (lt_of_lt_of_le (by have := v.pos; positivity)
    (clock_range w.region.small v.pos hz.1.clock).1) (Chord.safe_positive hz.1)]

end Gauge
end Critical.Shield.Method.Vary
