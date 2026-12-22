import Critical.TransitFlatZero
import Critical.TransitMidGrid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatDeltaInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)


variable {v : Input} {k : Grid 4} {X : ℝ}

private theorem scalar_error {V K S M T a b c u : ℝ} (hs : 0 ≤ S) (ht : S ≤ 1) (hu : 0 < u)
    (h₁ : |(a-b)/u - M| ≤ V) (h₂ : |S*(b-c)| ≤ K*|u|) (h₃ : |(S*a-S*c)/u| ≤ T) :
    |S*M| ≤ T+K+V := by
  have he : |S*((a-b)/u-M)| ≤ V := by
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans h₁
  have hh : |S*(b-c)/u| ≤ K := by
    rw [abs_div,abs_of_pos hu,div_le_iff₀ hu]
    rwa [abs_of_pos hu] at h₂
  rw [show S*M = ((S*a-S*c)/u-S*(b-c)/u)-S*((a-b)/u-M) by ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₃ hh)) he)

def EarlySlope (w v : Input) (T : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
    |(p.scalarAt (w+u • v) - p.scalarAt w)/u| ≤ T+ε

theorem scalar_row {T : ℝ} (b : g.ModeScale X N) (ha : N ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (v : Input)
    (hr : (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hf : p.EarlySlope w v T) :
    |radiusTime (-N/100) * p.physicalRow h hw 0 v| ≤
      T + (1024/β^2)*‖kinetic v.2.1‖ + (4*Real.exp (-(9*A)))*‖v‖ := by
  have ht := ((div_le_one q.beta).mp (scaled_time_small b)).trans q.short
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨u,h₁,⟨h₂,h₃⟩,h₄,hu⟩ := ((p.relative_secant h b ha hw v (k:=0) (.inl rfl) hr).and
    ((((p.frozen_translation h v ht).and (p.secant_mean h v 0)).filter_mono
      nhdsWithin_le_nhds).and ((hf ε he).and self_mem_nhdsWithin))).exists
  rw [h₃] at h₁
  exact (scalar_error (Mass.pos _).le ht (show 0 < u from hu) h₁ h₂ h₄).trans_eq (by ring)

end Shot
end Gauge
end Critical.Shield.Method.Vary
