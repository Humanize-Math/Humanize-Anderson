import Critical.PivotShooting

/-! The terminal observation is measured at the last block.
Bounds for the extra sensors may use the two velocity estimates
obtained by shooting. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}


namespace Shooting

def EndTest (s : Gauge W φ m B A) (w : Input) (n : ℕ) (r : Rules)
    (N θ C d g R : ℝ) (x : Velocity MatrixData) (D : ℝ) : Prop :=
  let v := reverseVelocity (Tangent.Radii.radius N A θ 0) g x
  |2*g*v.2.1 - d*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) →
  ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) →
  (∀ᶠ u in 𝓝[stateBox n] w, v ∈ (r.tests N n).good u) ∧
  ∀ L ∈ Icc A (2*N), ∀ z : s.Shot (-β*L), s.BeforeShot w (-β*L) (2*R) →
    ∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-β*L)) (Gauge.crudePrice m) →
      ∃ (U : (ℕ → Ω) → UnitTorusOperator) (u : ℝ), z.Annular w U ∧
        z.Points h (direction v) U (u*D) ∧ 0 ≤ u ∧ u ≤ Real.exp (A/32)

theorem tolerance (h : Regime C N θ) : C*N^(-1/50:ℝ) ≤ 1 := by
  have hn := zero_lt_one.trans_le h.ready.large
  have hl := (by linarith only [h.constant,h.ready.constant] : C ≤ N^θ).trans
    (Real.rpow_le_rpow_of_exponent_le h.ready.large
      (show θ ≤ 1/50 by linarith only [h.short]))
  rw [neg_div,Real.rpow_neg hn.le,← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr hl

variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)

def AtPoint (s : Gauge W φ m B A) (w : Input) (n : ℕ) (r : Rules) (R : ℝ) : Prop :=
  ∃ (T : Readings MatrixData) (d : ℝ), Estimates (T.m 0) (T.b 0) C d N g ∧
    ∀ a b, Matched (T.m 0) (T.b 0) C d N g a b →
      T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b ∧ T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        T.matrix (Tangent.Radii.count N A θ) x = 0 →
          EndTest s w n r N θ C d g R x (T.D (Tangent.Radii.count N A θ) x)

theorem at_point (hs : AtPoint h p hg hq s w n r R) : CenterTest s w n N C R r := by
  obtain ⟨T,d,he,ht⟩ := hs
  obtain ⟨a,b,hf,_⟩ := he.solve (zero_le_one.trans h.ready.large) hg (tolerance h)
  obtain ⟨hi,hb,hend⟩ := ht a b hf
  let z := pivot h p hg hq he hf hi hb
  refine ⟨z,fun ρ hρ => ?_⟩
  have hv := z.velocities_hit ρ hρ
  have h₀ := hend ρ ((finish h p hg hq he hf hi hb ρ).mp hρ)
  have heq := same h p hg hq he hf hi hb ρ
  change z.move ρ = _ at heq
  rw [heq] at hv
  obtain ⟨hm,hk⟩ := h₀ hv.1 hv.2
  refine ⟨by rw [heq];exact hm,?_⟩
  intro L hl z' h₁ h₂ hr
  obtain ⟨U,u,hU,hu,h₃,h₄⟩ := hk L hl z' h₁ hr (h₂ hr)
  have hy : -β*L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le)
    (s.pos.le.trans hl.1)
  exact ⟨U,_,u,hU,by rw [heq];exact hu,terminal_read h p hg hq he hf hi hb hy h₃ h₄⟩

end Shooting
end Critical.Shield.Method.Vary
