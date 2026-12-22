import PaperAlignment.UniformTracks
import PaperAlignment.TargetOpen
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateRatioFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def InPlate (α L : ℝ) (p : State) : Prop :=
  0 < p.2.1 ∧ |clock p/L-1| ≤ α/1000 ∧ ‖kinetic p‖ ≤ 1/Real.sqrt L

theorem InPlate.coupling {α : ℝ} (h : InPlate α L p) (hα : α ≤ 2*β) :
    CouplingMatrix β L p :=
  ⟨h.1,h.2.1.trans (by linarith only [hα]),h.2.2⟩

theorem height_at_radius {y u : ℝ} (hy : -β*L = y) (hx : Inside L x)
    (hi : MeanPath.Interior (v.sample x) P R u) :
    (v.sample x).r.logPoint (v.sample x).r.k = y ∧
    heightAt (v.sample x) P (v.sample x).r.k y = u*x.2.1^2 := by
  have he : (v.sample x).r.logPoint (v.sample x).r.k = y :=
    (final_radius (v.sample x)).trans hy
  have ht := hi.actual
  rw [terminalValue,he] at ht
  have hq : (v.sample x).i.variance = x.2.1^2 := by
    change (record v.pos x).g ^ 2 = x.2.1^2
    rw [(values v.pos x hx).2.1]
  exact ⟨he,by rw [← hq];exact ((eq_div_iff (v.sample x).i.variance_pos.ne').mp ht).symm⟩

/-- The parameter α specifies the letter β in the plate notation of the manuscript.
The mesh parameter β equals j*α/ρ, where L=ρ*N. -/
def PlateEstimate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B α ρ j δ ε : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ J in atTop,
    ∃ θ M S : ℝ, ∃ E > (0:ℝ), ∃ D > (0:ℝ),
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), L = ρ*N →
      ∀ p z : State, InPlate α L p → InPlate α L z →
      ∀ u : ℝ, |u| < R →
      (∃ c, v.TargetTrack J R T u p z c ∧
        ∀ t ∈ Icc (0:ℝ) 1,
          let f := fun y => Chord.atMass p z (t,y)
          let a := v.sample (f (c t))
          a.r.logPoint a.r.k = -(j*α)*N ∧
          heightAt a P a.r.k (-(j*α)*N) = u*(f (c t)).2.1^2 ∧
          ∀ y : ℝ, Inside L (f y) → MeanPath.Interior (v.sample (f y)) P R u → y = c t) ∧
      ∀ c : ℝ → ℝ, v.TargetTrack J R T u p z c →
      ∀ k : ℕ, ∀ i < k, ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
      (∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → v.NaturalBound p z c k i n r E θ M S) ∧
      ∀ b : State, ‖kinetic b - kinetic p‖ ≤ 2*(n:ℝ)^(-ε) → ‖kinetic b - kinetic z‖ ≤ 2*(n:ℝ)^(-ε) →
        ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → v.CoordStability N b p z c k i n r (D*N^(-δ))

theorem plate_estimate {α ρ j : ℝ} (ha : 0 < α) (hρ : ρ ∈ Icc (1:ℝ) 2)
    (hj : 1 ≤ j) (hβ : β = j*α/ρ)
    (h : NaturalFlows W φ m B) (h' : OpenFlows W φ m B δ ε) :
    PlateEstimate W φ m B α ρ j δ ε := by
  have hp := zero_lt_one.trans_le hρ.1
  have hc : α ≤ 2*β := by
    rw [hβ,← mul_div_assoc,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hρ.2 ha.le,mul_le_mul_of_nonneg_right hj ha.le]
  filter_upwards [h,h'] with R a a'
  filter_upwards [a,a'] with T a a'
  filter_upwards [a,a'] with J ⟨θ,M₁,S,E,hE,h₁⟩ ⟨D,hD,h₂⟩
  refine ⟨θ,M₁,S,E,hE,D,hD,?_⟩
  filter_upwards [h₁,h₂,eventually_gt_atTop (0:ℝ)] with N h₁ h₂ hN L v he p z hx hz u hu
  have hl : N ≤ L := (le_mul_of_one_le_left hN.le hρ.1).trans_eq he.symm
  have hr : L ≤ 2*N := he.trans_le (mul_le_mul_of_nonneg_right hρ.2 hN.le)
  have hy : -β*L = -(j*α)*N := by rw [he,hβ]; field_simp; ring
  have H := hx.coupling hc
  have H' := hz.coupling hc
  obtain ⟨⟨c,hc,hs⟩,hd⟩ := h₁ v hl hr p z H H' u hu
  refine ⟨⟨c,hc,?_⟩,?_⟩
  · intro t ht f a
    obtain ⟨_,hsafe,hi⟩ := hc.2 t ht
    have hh := height_at_radius hy hsafe.toInside hi
    exact ⟨hh.1,hh.2,(hs t ht).2⟩
  intro c hc k i hi n hn
  refine ⟨?_,fun b hb hz => (h₂ v hl hr n hn b p z H H' hb hz u hu).2 c hc k i hi⟩
  filter_upwards [hd c hc k i hi] with r hr hrr
  exact hr hrr n hn

end Gauge
end Critical.Shield.Method.Vary
