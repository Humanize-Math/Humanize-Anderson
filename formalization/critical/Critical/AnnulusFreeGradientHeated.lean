import Critical.AnnulusFreeGradientCover

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientHeatedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)
local notation "r₀" => Real.sqrt (s.grid.t (i+1))


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (π : ℕ → H →L[ℝ] RealTorusL2)

local notation "fee" => fun i => q.setup.M / (s.grid.t (i+1))

/-- Uniform layerwise estimates on the physical perturbations. The price per
unit layer is independent of the number of earlier mesh points. -/
structure PerturbationBounds (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (k : ℕ) (z : ℕ → Ω) (κ r D G : ℝ) (Q : UnitTorus → H → H) (L : ℝ) : Prop where
  plain : ∀ d : H, |w.2.1.2.1| * ‖π 0 d‖ ≤ D * ‖d‖
  layers : ∀ (d : H), ∀ i < k, q.setup.M / s.grid.t (i+1) *
    Spatial.Gate.energy (h.incidence π i z d) ≤ G * ‖d‖
  remote : ∀ c e : UnitTorus, L < dist c e → ∀ d : H,
    let Z := ‖d‖ * Real.exp (2*κ*(dist c e/r))
    weightedEnergy (-(4*κ)) r c (h.seedSheet π (Q c d)) ≤ D*Z ∧
      ∀ i < k, q.setup.M / s.grid.t (i+1) *
        weightedEnergy (-(4*κ)) r c (h.incidence π i z (Q c d)) ≤ G*Z

variable {Q : UnitTorus → H → H} {L D G P₀ : ℝ}

theorem heated_gradient (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (hk : 0 < κ) (hG : 0 ≤ G)
    (hcol : ∀ x, HeatedColumn s k (column a z ht x) x (4*κ) r U T)
    (hd : h.PerturbationBounds π k z κ r D G Q L)
    (hP : (a.base^2)⁻¹ * packageCost q.setup (by positivity : 0 < 4*κ) r C T U D G ≤ P₀) :
    Nonempty (h.GradientCharges π k z a ht κ r P₀ Q L) := by
  have hk' : 0 < 4*κ := by positivity
  refine ⟨⟨U,sparsePrice s k hk' r b C T,
    h.charged_columns hj hr hu hb hc ha hk hcol,?_,?_⟩⟩
  · intro d
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (norm_nonneg d))
    rw [mul_assoc (a.base^2)⁻¹]
    exact mul_le_mul_of_nonneg_left (package_fee hj hr hb hb' hc ht' hk' hG
      (norm_nonneg d) _ (hd.plain d) (hd.layers d)) (by positivity)
  intro c e he d
  let Z := ‖d‖ * Real.exp (2*κ*(dist c e/r))
  have hZ : 0 ≤ Z := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨h₀,h₁⟩ := hd.remote c e he d
  rw [mul_assoc P₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP hZ)
  rw [mul_assoc (a.base^2)⁻¹]
  exact mul_le_mul_of_nonneg_left (package_fee hj hr hb hb' hc ht' hk' hG hZ _
    h₀ h₁) (by positivity)

end Gauge.Room
end Critical.Shield.Method.Vary
